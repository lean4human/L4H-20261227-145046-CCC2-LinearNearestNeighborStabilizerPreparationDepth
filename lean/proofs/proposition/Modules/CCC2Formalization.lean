-- SPDX-License-Identifier: CC-BY-4.0
import Target

def CCC2Statement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ U : LineTableau n,
    U ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) →
    ∃ V W : LineTableau n, lineSynthesizable (n + (n + 1) / 2 + 3) V ∧
      linePreservesZeroStateSubspace W ∧ V = U * W

/-
Lean formalization of the fixed-output-order stabilizer preparation bound
from Goubault de Brugière, Javadi-Abhari, Cam and Martiel, arXiv:2612.39560v1,
Theorem 6 and Section 4. The row and column sorting, phase corrections,
and box schedules below are checked against the frozen tableau semantics.
-/

/- GraphReduction -/
open Matrix
namespace LineReduction
variable {n : ℕ} (U : LineTableau n)

private def pick (s : Fin n → Bool) (i : Fin n) : LinePauliIndex n :=
  if s i then Sum.inr i else Sum.inl i

private def part (s : Fin n → Bool) := U.submatrix (pick s) Sum.inr

private def alt (s : Fin n → Bool) := U.submatrix (fun i => if s i then Sum.inl i else Sum.inr i) Sum.inr

private def liftX (x : Fin n → ZMod 2) : LinePauliIndex n → ZMod 2 :=
  Sum.elim 0 x

private lemma apply_right (i : LinePauliIndex n) (x : Fin n → ZMod 2) :
    (U *ᵥ liftX x) i = ∑ j, U i (.inr j) * x j := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, liftX]

private lemma pairing (x y : LinePauliIndex n → ZMod 2) :
    x ⬝ᵥ (J (Fin n) (ZMod 2) *ᵥ y) =
      ∑ i : Fin n, (x (.inl i) * y (.inr i) + x (.inr i) * y (.inl i)) := by
  simp [J, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply,
    ZMod.neg_eq_self_mod_two, Finset.sum_add_distrib]

private lemma paired (hu : U ∈ symplecticGroup (Fin n) (ZMod 2))
    (s : Fin n → Bool) (x y : Fin n → ZMod 2) (hx : part U s *ᵥ x = 0) :
    ∑ i, (alt U s *ᵥ x) i * (part U s *ᵥ y) i = 0 := by
  have h : (U *ᵥ liftX x) ⬝ᵥ (J (Fin n) (ZMod 2) *ᵥ (U *ᵥ liftX y)) = 0 := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec, mulVec_mulVec,
        SymplecticGroup.mem_iff'.mp hu, pairing]
    simp [liftX]
  rw [pairing] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  have hi := congrFun hx i
  cases e : s i <;> simp [part, alt, pick, mulVec, dotProduct, Fintype.sum_sum_type, liftX, e] at hi ⊢ <;>
    simp [hi]

private lemma alt_nonzero (hu : U ∈ symplecticGroup (Fin n) (ZMod 2))
    (s : Fin n → Bool) (x : Fin n → ZMod 2) (hx : part U s *ᵥ x = 0)
    (hne : x ≠ 0) : ∃ i, (alt U s *ᵥ x) i ≠ 0 := by
  by_contra! h
  apply hne
  have hz : U *ᵥ liftX x = U *ᵥ 0 := by
    rw [mulVec_zero]
    funext j
    rw [apply_right]
    cases j with
    | inl i | inr i =>
      have hi := congrFun hx i
      have hi' := h i
      cases e : s i <;> simp [part, alt, pick, mulVec, dotProduct, e] at hi hi' ⊢ <;> assumption
  have hh := Matrix.mulVec_injective_iff_isUnit.mpr
    (U.isUnit_iff_isUnit_det.mpr (SymplecticGroup.symplectic_det hu)) hz
  exact funext fun i => congrFun hh (.inr i)

/-- A symplectic tableau admits an invertible minor of its right half
    formed by selecting exactly one row of each wire. -/
theorem transversal (hu : U ∈ symplecticGroup (Fin n) (ZMod 2)) :
    ∃ s : Fin n → Bool, IsUnit (U.submatrix
      (fun i => if s i then Sum.inr i else Sum.inl i) Sum.inr).det := by
  classical
  let ker := fun s : Fin n → Bool =>
    Finset.univ.filter fun x : Fin n → ZMod 2 => part U s *ᵥ x = 0
  have mem (s : Fin n → Bool) (x : Fin n → ZMod 2) :
      x ∈ ker s ↔ part U s *ᵥ x = 0 := by simp [ker]
  obtain ⟨s, _, hmin⟩ := Finset.univ.exists_min_image
    (fun s => (ker s).card) Finset.univ_nonempty
  refine ⟨s, (part U s).isUnit_iff_isUnit_det.mp (mulVec_injective_iff_isUnit.mp ?_)⟩
  intro a b hab
  let x := a - b
  have hx : part U s *ᵥ x = 0 := by rw [show x = a - b from rfl, mulVec_sub, hab, sub_self]
  by_contra hab'
  obtain ⟨i, hi⟩ := alt_nonzero U hu s x hx (sub_ne_zero.mpr hab')
  let t := Function.update s i (!s i)
  have ti (y : Fin n → ZMod 2) : (part U t *ᵥ y) i = (alt U s *ᵥ y) i := by
    cases e : s i <;> simp [part, alt, pick, mulVec, dotProduct, t, e]
  have strict : ker t ⊂ ker s := by
    constructor
    · intro y hy
      rw [mem] at hy ⊢
      have rest (j : Fin n) (hj : j ≠ i) : (part U s *ᵥ y) j = 0 := by
        have h := congrFun hy j
        simpa [part, pick, mulVec, dotProduct, t, hj] using h
      funext j
      by_cases hj : j = i
      · subst j
        have h := paired U hu s x y hx
        rw [Finset.sum_eq_single i (fun k _ hk => by rw [rest k hk, mul_zero])
          (fun h => (h (Finset.mem_univ i)).elim)] at h
        exact (mul_eq_zero.mp h).resolve_left hi
      · exact rest j hj
    · intro h
      have bad := (mem t x).mp (h ((mem s x).mpr hx))
      exact hi ((ti x).symm.trans (congrFun bad i))
  exact (Nat.not_lt_of_ge (hmin t (Finset.mem_univ t))) (Finset.card_lt_card strict)
end LineReduction

open Matrix
namespace LineReduction

variable {n : ℕ} (s : Fin n → Bool)

def swapRows : LinePauliIndex n → LinePauliIndex n
  | .inl i => if s i then .inr i else .inl i
  | .inr i => if s i then .inl i else .inr i

theorem swapRows_inv (r : LinePauliIndex n) : swapRows s (swapRows s r) = r := by
  cases r with
  | inl i | inr i => cases h : s i <;> simp [swapRows, h]

theorem swapRows_wire (r : LinePauliIndex n) : lineWire (swapRows s r) = lineWire r := by
  cases r with
  | inl i | inr i => cases h : s i <;> simp [swapRows, h, lineWire]

def localSwap : LineTableau n := (1 : LineTableau n).submatrix (swapRows s) id

theorem localSwap_mul (U : LineTableau n) (r c : LinePauliIndex n) :
    (localSwap s * U) r c = U (swapRows s r) c := by
  simp [localSwap, mul_apply, Matrix.one_apply]

theorem localSwap_sq : localSwap s * localSwap s = 1 := by
  ext r c
  rw [localSwap_mul]
  change (1 : LineTableau n) (swapRows s (swapRows s r)) c = _
  rw [swapRows_inv]

theorem localSwap_local : lineLocal (localSwap s) := by
  constructor
  · rw [SymplecticGroup.mem_iff]
    ext r c
    rw [mul_apply]
    simp only [localSwap_mul, transpose_apply]
    have col (x : LinePauliIndex n) : localSwap s c x = if swapRows s c = x then 1 else 0 := by
      simp [localSwap, Matrix.one_apply]
    simp only [col, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have neg : (-1 : ZMod 2) = 1 := by decide
    rcases r with i | i <;> rcases c with j | j <;>
      by_cases h : i = j
    all_goals
      first
      | subst j; cases hi : s i <;> simp [swapRows, hi, J, neg]
      | cases hi : s i <;> cases hj : s j <;> simp [swapRows, hi, hj, J, h]
  · intro r c h
    have h' : swapRows s r ≠ c := fun e => h ((swapRows_wire s r).symm.trans (congrArg lineWire e))
    simp [localSwap, h']

end LineReduction
open Matrix
namespace LineReduction
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)
variable {n : ℕ}

def graph (S : Square n) : LineTableau n := fromBlocks 0 1 (-1) S

theorem graph_mem (S : Square n) (hs : Sᵀ = S) :
    graph S ∈ symplecticGroup (Fin n) (ZMod 2) := by
  rw [graph, SymplecticGroup.fromBlocks_mem_iff]
  simp [hs]

theorem normalize (A B C D : Square n)
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin n) (ZMod 2))
    (hb : IsUnit B.det) :
    ∃ S : Square n, Sᵀ = S ∧ ∃ P, linePreservesZeroStateSubspace P ∧
      fromBlocks A B C D = graph S * P := by
  let S := D * B⁻¹
  have hs : Sᵀ = S := by
    have eq := (SymplecticGroup.fromBlocks_mem_iff.mp h).2.1
    have ht : IsUnit Bᵀ.det := by simpa using hb
    unfold S
    rw [transpose_mul, transpose_nonsing_inv]
    calc
      _ = Bᵀ⁻¹ * (Dᵀ * B) * B⁻¹ := by rw [mul_assoc Bᵀ⁻¹, mul_nonsing_inv_cancel_right _ _ hb]
      _ = _ := by rw [← eq, nonsing_inv_mul_cancel_left _ _ ht]
  let g : symplecticGroup (Fin n) (ZMod 2) := ⟨graph S, graph_mem S hs⟩
  have inv : (↑g⁻¹ : LineTableau n) = fromBlocks S (-1) 1 0 := by
    have e : graph S * fromBlocks S (-1) 1 0 = 1 := by
      simp [graph, fromBlocks_multiply, fromBlocks_one]
    have l : (↑g⁻¹ : LineTableau n) * graph S = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [← mul_one (↑g⁻¹ : LineTableau n), ← e, ← mul_assoc, l, one_mul]
  refine ⟨S, hs, (↑g⁻¹ : LineTableau n) * fromBlocks A B C D,
    ⟨Submonoid.mul_mem _ g⁻¹.property h, ?_⟩, ?_⟩
  · intro i j
    rw [inv, fromBlocks_multiply, fromBlocks_apply₁₂]
    simp [S, nonsing_inv_mul_cancel_right _ _ hb]
    exact CharTwo.add_self_eq_zero _
  · have r : graph S * (↑g⁻¹ : LineTableau n) = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [← mul_assoc, r, one_mul]
end LineReduction
open Matrix
namespace LineReduction
variable {n d : ℕ} {L V : LineTableau n}

theorem local_mul (hl : lineLocal L) (hv : lineLocal V) : lineLocal (L * V) := by
  refine ⟨Submonoid.mul_mem _ hl.1 hv.1, ?_⟩
  intro i j h
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : lineWire i = lineWire k
  · rw [hv.2 k j (by rwa [← e]), mul_zero]
  · rw [hl.2 i k e, zero_mul]

theorem dress (hl : lineLocal L) (hv : lineSynthesizable d V) :
    lineSynthesizable d (L * V) := by
  obtain ⟨a, steps, ha, hd, hs, rfl⟩ := hv
  induction steps using List.reverseRecOn with
  | nil => exact ⟨L * a, [], local_mul hl ha, hd, by simp, rfl⟩
  | append_singleton t b _ =>
    have hb := hs b (by simp)
    refine ⟨a, t ++ [(b.1, L * b.2)], ha, by simpa using hd, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hs p (by simp [h])
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨hb.1, local_mul hl hb.2⟩
    · simp [lineCircuit, mul_assoc]
end LineReduction
open Matrix
namespace LineReduction
variable {n d : ℕ}

theorem via_graph (U : LineTableau n) (hu : U ∈ symplecticGroup (Fin n) (ZMod 2))
    (prepare : ∀ S : Square n, Sᵀ = S →
      ∃ V W : LineTableau n, lineSynthesizable d V ∧
        linePreservesZeroStateSubspace W ∧ V = graph S * W) :
    ∃ V W : LineTableau n, lineSynthesizable d V ∧
      linePreservesZeroStateSubspace W ∧ V = U * W := by
  obtain ⟨s, hs⟩ := transversal U hu
  let T := localSwap s * U
  have ht : T ∈ symplecticGroup (Fin n) (ZMod 2) :=
    Submonoid.mul_mem _ (localSwap_local s).1 hu
  have hb : IsUnit T.toBlocks₁₂.det := by
    have e : T.toBlocks₁₂ = U.submatrix
        (fun i => if s i then Sum.inr i else Sum.inl i) Sum.inr := by
      ext i j
      exact localSwap_mul s U (.inl i) (.inr j)
    rwa [e]
  have h := normalize T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂
    (by rwa [fromBlocks_toBlocks]) hb
  rw [fromBlocks_toBlocks] at h
  obtain ⟨S, sym, P, hp, e⟩ := h
  let p : symplecticGroup (Fin n) (ZMod 2) := ⟨P, hp.1⟩
  have right : P * (↑p⁻¹ : LineTableau n) = 1 := congrArg Subtype.val (mul_inv_cancel p)
  have left : (↑p⁻¹ : LineTableau n) * P = 1 := congrArg Subtype.val (inv_mul_cancel p)
  have hi : linePreservesZeroStateSubspace (↑p⁻¹ : LineTableau n) := by
    refine ⟨p⁻¹.property, ?_⟩
    intro i j
    have hh := hp.2
    have b : P.toBlocks₁₂ = 0 := by ext a b; exact hh a b
    have l := left
    have r := right
    generalize (↑p⁻¹ : LineTableau n) = Q at l r ⊢
    rw [← fromBlocks_toBlocks Q, ← fromBlocks_toBlocks P, b, fromBlocks_multiply,
      ← fromBlocks_one, fromBlocks_inj] at l r
    have z := l.2.1
    simp only [mul_zero, zero_add] at z
    have w := l.2.2.2
    simp only [mul_zero, zero_add] at w
    have wr := mul_eq_one_comm.mp w
    have zz := congrArg (fun M => M * Q.toBlocks₂₂) z
    simp only [mul_assoc, wr, mul_one, zero_mul] at zz
    exact congrFun (congrFun zz i) j
  obtain ⟨V, W, hv, hw, ev⟩ := prepare S sym
  refine ⟨localSwap s * V, (↑p⁻¹ : LineTableau n) * W, dress (localSwap_local s) hv, ?_, ?_⟩
  · refine ⟨Submonoid.mul_mem _ hi.1 hw.1, ?_⟩
    intro i j
    simp [mul_apply, Fintype.sum_sum_type, hi.2, hw.2]
  · have eq : T * (↑p⁻¹ : LineTableau n) = graph S := by
      rw [e, mul_assoc, right, mul_one]
    rw [ev, ← eq]
    unfold T
    simp only [← mul_assoc, localSwap_sq, one_mul]
theorem graph_iff : CCC2Statement ↔
    ∀ n : ℕ, 0 < n → ∀ S : Square n, Sᵀ = S →
      ∃ V W : LineTableau n, lineSynthesizable (n + (n + 1) / 2 + 3) V ∧
        linePreservesZeroStateSubspace W ∧ V = graph S * W := by
  constructor
  · intro h n hn S hs
    exact h n hn (graph S) (graph_mem S hs)
  · intro h n hn U hu
    exact via_graph U hu (h n hn)
end LineReduction

/- Transport -/
open Matrix
namespace LineReduction
variable {n d : ℕ}

def Ready (S : Square n) (depth : ℕ) : Prop :=
  ∃ V W : LineTableau n, lineSynthesizable depth V ∧
    linePreservesZeroStateSubspace W ∧ V = graph S * W

theorem preserves_mul {P Q : LineTableau n}
    (hp : linePreservesZeroStateSubspace P) (hq : linePreservesZeroStateSubspace Q) :
    linePreservesZeroStateSubspace (P * Q) := by
  refine ⟨Submonoid.mul_mem _ hp.1 hq.1, ?_⟩
  intro i j
  simp [mul_apply, Fintype.sum_sum_type, hp.2, hq.2]

theorem empty_graph (n d : ℕ) : Ready (0 : Square n) d := by
  have h : lineLocal (graph (0 : Square n)) := by
    refine ⟨graph_mem _ (by simp), ?_⟩
    intro i j h
    cases i <;> cases j <;> simp [graph, Matrix.one_apply, lineWire] at h ⊢ <;> simp [h]
  refine ⟨graph 0, 1, ⟨graph 0, [], h, Nat.zero_le _, by simp, rfl⟩,
    ⟨Submonoid.one_mem _, ?_⟩, (mul_one _).symm⟩
  intro i j
  simp

def shear (D : Square n) : LineTableau n := fromBlocks 1 0 D 1

theorem shear_graph (D S : Square n) : shear D * graph S = graph (D + S) := by
  simp [shear, graph, fromBlocks_multiply]

theorem add_diagonal {S D : Square n} (h : Ready S d) (hd : Dᵀ = D)
    (hz : ∀ i j, i ≠ j → D i j = 0) : Ready (D + S) d := by
  have hl : lineLocal (shear D) := by
    constructor
    · rw [shear, SymplecticGroup.fromBlocks_mem_iff]
      simp [hd]
    · intro i j e
      cases i <;> cases j <;> simp [lineWire] at e <;> simp [shear, e, hz _ _ e]
  obtain ⟨V, W, hv, hw, rfl⟩ := h
  exact ⟨_, W, dress hl hv, hw, by rw [← mul_assoc, shear_graph]⟩

def linearGate (A : Square n) : LineTableau n := fromBlocks A 0 0 Aᵀ

theorem linear_preserves (A : Square n) (ha : A * A = 1) :
    linePreservesZeroStateSubspace (linearGate A) := by
  refine ⟨?_, fun _ _ => rfl⟩
  rw [linearGate, SymplecticGroup.fromBlocks_mem_iff]
  have ht := congrArg Matrix.transpose ha
  simp only [transpose_mul, transpose_one] at ht
  simp [ht]

theorem linear_graph (A S : Square n) (ha : A * A = 1) :
    linearGate A * graph S = graph (Aᵀ * S * A) * linearGate Aᵀ := by
  simp [linearGate, transpose_transpose, graph, fromBlocks_multiply, mul_assoc, ha]

end LineReduction

/- Append -/
open Matrix

namespace LineReduction
variable {n d e : ℕ} {A B : LineTableau n}

theorem local_one (n : ℕ) : lineLocal (1 : LineTableau n) := by
  refine ⟨Submonoid.one_mem _, ?_⟩
  intro i j hij
  exact Matrix.one_apply_ne (fun h => hij (congrArg lineWire h))

theorem synth_local (ha : lineLocal A) : lineSynthesizable 0 A :=
  ⟨A, [], ha, le_refl _, by simp, rfl⟩

theorem synth_layer (ha : lineCnotLayer A) : lineSynthesizable 1 A := by
  refine ⟨1, [(A, 1)], local_one n, le_refl _, ?_, ?_⟩
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨ha, local_one n⟩
  · simp [lineCircuit]

theorem synth_mono (ha : lineSynthesizable d A) (h : d ≤ e) : lineSynthesizable e A := by
  obtain ⟨a, t, hl, hd, hs, he⟩ := ha
  exact ⟨a, t, hl, hd.trans h, hs, he⟩

theorem circuit_right (a b : LineTableau n) (steps : List (LineTableau n × LineTableau n)) :
    lineCircuit (a * b) steps = lineCircuit a steps * b := by
  induction steps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    change lineCircuit (p.2 * p.1 * (a * b)) ps = lineCircuit (p.2 * p.1 * a) ps * b
    rw [← mul_assoc, ih]

theorem synth_mul (ha : lineSynthesizable d A) (hb : lineSynthesizable e B) :
    lineSynthesizable (d + e) (A * B) := by
  obtain ⟨a, t, hl, hd, hs, rfl⟩ := ha
  obtain ⟨b, u, hk, he, hr, hu⟩ := dress hl hb
  refine ⟨b, u ++ t, hk, ?_, ?_, ?_⟩
  · rw [List.length_append, Nat.add_comm]
    exact Nat.add_le_add hd he
  · intro p hp
    exact (List.mem_append.mp hp).elim (hr p) (hs p)
  · rw [← circuit_right, ← hu]
    simp only [lineCircuit, List.foldl_append]
end LineReduction

/- Gates -/
open Matrix
namespace LineReduction
variable {n : ℕ} (c t : Fin n)

def xorGate := (1 : Matrix (Fin n) (Fin n) (ZMod 2)) + Matrix.single t c 1

theorem cnot_blocks :
    lineCnot c t = Matrix.fromBlocks (xorGate c t) 0 0 (xorGate c t)ᵀ := by
  ext (i | i) (j | j) <;>
    simp [lineCnot, xorGate, Matrix.single_apply, Matrix.one_apply, and_comm]

theorem xorGate_sq (h : lineAdjacent c t) : xorGate c t * xorGate c t = 1 := by
  have hct : c ≠ t := by
    unfold lineAdjacent at h
    intro e
    subst t
    omega
  unfold xorGate
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hct, add_zero, add_assoc]
  have hx : (Matrix.single t c (1 : ZMod 2)) + Matrix.single t c 1 = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply]
    exact CharTwo.add_self_eq_zero _
  rw [hx, add_zero]

theorem cnot_sq (h : lineAdjacent c t) : lineCnot c t * lineCnot c t = 1 := by
  have ht := congrArg Matrix.transpose (xorGate_sq c t h)
  rw [transpose_mul, transpose_one] at ht
  simp [cnot_blocks, fromBlocks_multiply, xorGate_sq c t h, ht, fromBlocks_one]

theorem cnot_mem (h : lineAdjacent c t) :
    lineCnot c t ∈ symplecticGroup (Fin n) (ZMod 2) := by
  have ht := congrArg Matrix.transpose (xorGate_sq c t h)
  rw [transpose_mul, transpose_one] at ht
  rw [cnot_blocks, SymplecticGroup.fromBlocks_mem_iff]
  simp [ht]

end LineReduction

/- LayerGates -/
open Matrix
namespace LineReduction
variable {n : ℕ}

def layerX (gates : List (Fin n × Fin n)) :=
  (gates.map (fun p => xorGate p.1 p.2)).prod

theorem xorGate_comm {g h : Fin n × Fin n} (hd : lineDisjoint g h) :
    xorGate g.1 g.2 * xorGate h.1 h.2 = xorGate h.1 h.2 * xorGate g.1 g.2 := by
  simp only [xorGate, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hd.2.1,
    Matrix.single_mul_single_of_ne _ _ _ _ hd.2.2.1.symm, add_zero]
  rw [add_assoc, add_assoc, add_comm (Matrix.single h.2 h.1 _)]

theorem xorGate_layer_comm (g : Fin n × Fin n) (gates : List (Fin n × Fin n))
    (hd : ∀ h ∈ gates, lineDisjoint g h) :
    xorGate g.1 g.2 * layerX gates = layerX gates * xorGate g.1 g.2 := by
  induction gates with
  | nil => simp [layerX]
  | cons h t ih =>
    have step := ih (fun p hp => hd p (List.mem_cons_of_mem _ hp))
    change xorGate g.1 g.2 * (xorGate h.1 h.2 * layerX t) =
      xorGate h.1 h.2 * layerX t * xorGate g.1 g.2
    rw [← mul_assoc, xorGate_comm (hd h (by simp)), mul_assoc, step, mul_assoc]

theorem layer_blocks (gates : List (Fin n × Fin n)) (hd : gates.Pairwise lineDisjoint) :
    (gates.map (fun p => lineCnot p.1 p.2)).prod =
      fromBlocks (layerX gates) 0 0 (layerX gates)ᵀ := by
  induction gates with
  | nil => simp [layerX, fromBlocks_one]
  | cons g t ih =>
    obtain ⟨hg, ht⟩ := List.pairwise_cons.mp hd
    have tr := congrArg Matrix.transpose (xorGate_layer_comm g t hg)
    rw [transpose_mul, transpose_mul] at tr
    rw [List.map_cons, List.prod_cons, ih ht, cnot_blocks, fromBlocks_multiply]
    change _ = fromBlocks (xorGate g.1 g.2 * layerX t) 0 0 (xorGate g.1 g.2 * layerX t)ᵀ
    simp [tr]

theorem layerX_sq (gates : List (Fin n × Fin n))
    (ha : ∀ p ∈ gates, lineAdjacent p.1 p.2) (hd : gates.Pairwise lineDisjoint) :
    layerX gates * layerX gates = 1 := by
  induction gates with
  | nil => simp [layerX]
  | cons g t ih =>
    obtain ⟨hg, ht⟩ := List.pairwise_cons.mp hd
    have step := ih (fun p hp => ha p (List.mem_cons_of_mem _ hp)) ht
    change xorGate g.1 g.2 * layerX t * (xorGate g.1 g.2 * layerX t) = 1
    rw [mul_assoc, ← mul_assoc (layerX t), ← xorGate_layer_comm g t hg, mul_assoc, step, mul_one,
      xorGate_sq _ _ (ha g (by simp))]

theorem layer_spec {A : LineTableau n} (h : lineCnotLayer A) :
    ∃ B : Matrix (Fin n) (Fin n) (ZMod 2), B * B = 1 ∧ A = fromBlocks B 0 0 Bᵀ := by
  obtain ⟨gates, ha, hd, rfl⟩ := h
  exact ⟨layerX gates, layerX_sq gates ha hd, layer_blocks gates hd⟩

end LineReduction

/- Edges -/
open Matrix
namespace LineReduction
variable {n : ℕ} (s : Fin n → Bool)

def edge (c t : Fin n) : Square n := single t c 1 + single c t 1

theorem swap_right (U : LineTableau n) (i j : LinePauliIndex n) :
    (U * localSwap s) i j = U i (swapRows s j) := by
  have e (k : LinePauliIndex n) : swapRows s k = j ↔ k = swapRows s j := by
    constructor
    · intro h
      rw [← h, swapRows_inv]
    · intro h
      rw [h, swapRows_inv]
  simp [mul_apply, localSwap, Matrix.one_apply, e]

theorem swap_single (a b : LinePauliIndex n) :
    localSwap s * Matrix.single a b 1 * localSwap s =
      Matrix.single (swapRows s a) (swapRows s b) 1 := by
  ext i j
  have e (k l : LinePauliIndex n) : swapRows s k = l ↔ k = swapRows s l := by
    constructor
    · intro h
      rw [← h, swapRows_inv]
    · intro h
      rw [h, swapRows_inv]
  rw [swap_right, localSwap_mul]
  simp [Matrix.single_apply, e]

theorem cz (c t : Fin n) (hc : s c = false) (ht : s t = true) :
    localSwap s * lineCnot c t * localSwap s = shear (edge c t) := by
  rw [lineCnot, Matrix.mul_add, Matrix.mul_add, mul_one, Matrix.add_mul, Matrix.add_mul,
    localSwap_sq, swap_single, swap_single]
  simp only [swapRows, hc, ht, Bool.false_eq_true, ite_false, ite_true]
  ext (i | i) (j | j) <;> simp [shear, edge, Matrix.single_apply, Matrix.one_apply]

def edges (gs : List (Fin n × Fin n)) : Square n :=
  (gs.map (fun p => edge p.1 p.2)).sum

theorem batch (gs : List (Fin n × Fin n))
    (hs : ∀ p ∈ gs, s p.1 = false ∧ s p.2 = true) :
    localSwap s * (gs.map (fun p => lineCnot p.1 p.2)).prod * localSwap s =
      shear (edges gs) := by
  induction gs with
  | nil =>
    simp [edges, localSwap_sq, shear, fromBlocks_one]
  | cons p gs ih =>
    obtain ⟨hc, ht⟩ := hs p (by simp)
    specialize ih (fun q h => hs q (by simp [h]))
    have e : edges (p :: gs) = edge p.1 p.2 + edges gs := by simp [edges]
    have prod (D E : Square n) : shear (D + E) = shear D * shear E := by
      simp [shear, fromBlocks_multiply]
    rw [e, List.map_cons, List.prod_cons, prod, ← cz s _ _ hc ht, ← ih]
    simp only [← mul_assoc, mul_assoc _ (localSwap s) (localSwap s), localSwap_sq, mul_one]

theorem adjacent_edges (gs : List (Fin n × Fin n))
    (ha : ∀ p ∈ gs, lineAdjacent p.1 p.2) (hd : gs.Pairwise lineDisjoint) :
    lineSynthesizable 1 (shear (edges gs)) := by
  let mask : Fin n → Bool := fun i => decide (i ∈ gs.map Prod.snd)
  have separate (p q : Fin n × Fin n) (hp : p ∈ gs) (hq : q ∈ gs) :
      p.1 ≠ q.2 := by
    let : Std.Symm (@lineDisjoint n) :=
      ⟨fun a b h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩⟩
    by_cases e : p = q
    · subst q
      have h := ha p hp
      obtain ⟨a, b⟩ := p
      simp only [lineAdjacent] at h
      intro e
      change a = b at e
      subst b
      omega
    · exact (hd.forall hp hq e).2.1
  have hh (p : Fin n × Fin n) (hp : p ∈ gs) :
      mask p.1 = false ∧ mask p.2 = true := by
    constructor
    · change decide (p.1 ∈ gs.map Prod.snd) = false
      simp only [decide_eq_false_iff_not, List.mem_map]
      rintro ⟨q, hq, eq⟩
      exact separate p q hp hq eq.symm
    · change decide (p.2 ∈ gs.map Prod.snd) = true
      exact decide_eq_true (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [← batch mask gs hh]
  have hl := synth_local (localSwap_local mask)
  have hgate : lineCnotLayer (gs.map (fun p => lineCnot p.1 p.2)).prod :=
    ⟨gs, ha, hd, rfl⟩
  exact synth_mul (synth_mul hl (synth_layer hgate)) hl

theorem add_edges (S : Square n) (h : Ready S d) (gs : List (Fin n × Fin n))
    (ha : ∀ p ∈ gs, lineAdjacent p.1 p.2) (hd : gs.Pairwise lineDisjoint) :
    Ready (edges gs + S) (1 + d) := by
  obtain ⟨V, W, hv, hw, rfl⟩ := h
  exact ⟨_, W, synth_mul (adjacent_edges gs ha hd) hv, hw, by rw [← mul_assoc, shear_graph]⟩

theorem congruence_layer (S : Square n) (h : Ready S d) {G : LineTableau n}
    (hg : lineCnotLayer G) :
    ∃ A : Square n, G = linearGate A ∧ Ready (Aᵀ * S * A) (1 + d) := by
  obtain ⟨A, ha, rfl⟩ := layer_spec hg
  obtain ⟨V, W, hv, hw, rfl⟩ := h
  have ht := congrArg Matrix.transpose ha
  simp only [transpose_mul, transpose_one] at ht
  refine ⟨A, rfl, _, linearGate Aᵀ * W, synth_mul (synth_layer hg) hv,
    preserves_mul (linear_preserves _ ht) hw, ?_⟩
  change linearGate A * (graph S * W) = _
  rw [← mul_assoc, linear_graph A S ha, mul_assoc]

end LineReduction

/- Schedule -/
open Matrix
namespace LineReduction
variable {n d : ℕ}
abbrev Matching (n : ℕ) := List (Fin n × Fin n)
def Legal (g : Matching n) : Prop :=
  (∀ p ∈ g, lineAdjacent p.1 p.2) ∧ g.Pairwise lineDisjoint

inductive Schedule : Square n → ℕ → Prop where
  | start : Schedule 0 0
  | phase {S : Square n} {k : ℕ} (h : Schedule S k)
      (g : Matching n) (legal : Legal g) : Schedule (edges g + S) (k + 1)
  | xor {S : Square n} {k : ℕ} (h : Schedule S k)
      (g : Matching n) (legal : Legal g) :
      Schedule ((layerX g)ᵀ * S * layerX g) (k + 1)
  | diag {S : Square n} {k : ℕ} (h : Schedule S k)
      (D : Square n) (hd : Dᵀ = D) (hz : ∀ i j, i ≠ j → D i j = 0) :
      Schedule (D + S) k

theorem compile_schedule {S : Square n} (h : Schedule S d) : Ready S d := by
  induction h with
  | start => exact empty_graph n 0
  | phase _ g legal ih =>
    rw [Nat.add_comm]
    exact add_edges _ ih g legal.1 legal.2
  | xor _ g legal ih =>
    have hg : lineCnotLayer (linearGate (layerX g)) :=
      ⟨g, legal.1, legal.2, (layer_blocks g legal.2).symm⟩
    obtain ⟨A, he, h⟩ := congruence_layer _ ih hg
    have eq : layerX g = A := (fromBlocks_inj.mp he).1
    rw [eq, Nat.add_comm]
    exact h
  | diag _ _ hd hz ih => exact add_diagonal ih hd hz

theorem schedule_suffices
    (construct : ∀ n : ℕ, 0 < n → ∀ S : Square n, Sᵀ = S →
      ∃ k, k ≤ n + (n + 1) / 2 + 3 ∧ Schedule S k) :
    CCC2Statement := by
  apply graph_iff.mpr
  intro n hn S hs
  obtain ⟨k, hk, h⟩ := construct n hn S hs
  obtain ⟨V, W, hv, hw, eq⟩ := compile_schedule h
  exact ⟨V, W, synth_mono hv hk, hw, eq⟩
end LineReduction

/- Timing -/
namespace LineReduction.StairTiming

/-- Round zero is the outer staircase. Each later round has two fewer wires.
An edge is indexed by the smaller endpoint, including the final mutual edge. -/
def Valid (n r j : ℕ) : Prop := 2 * r + j + 2 ≤ n

/-- Synthesis inverts elimination and runs larger rounds and higher edges first. -/
def slot (n r j : ℕ) : ℕ := n - (2 * r + j + 2)

def Earlier (r j s k : ℕ) : Prop := s < r ∨ (r = s ∧ k < j)

def Meet (j k : ℕ) : Prop := j ≤ k + 1 ∧ k ≤ j + 1

theorem slot_bound {n r j : ℕ} (h : Valid n r j) : slot n r j < n - 1 := by
  unfold Valid at h
  unfold slot
  omega

theorem ordered_slots {n r j s k : ℕ} (h : Valid n r j) (q : Valid n s k)
    (order : Earlier r j s k) (overlap : Meet j k) : slot n r j < slot n s k := by
  unfold Valid at h q
  unfold slot
  obtain ⟨hjk, hkj⟩ := overlap
  rcases order with hsr | ⟨hrs, hkj'⟩ <;> omega

theorem separated_of_same_slot {n r j s k : ℕ} (h : Valid n r j) (q : Valid n s k)
    (distinct : (r,j) ≠ (s,k)) (time : slot n r j = slot n s k) :
    j + 1 < k ∨ k + 1 < j := by
  unfold Valid at h q
  unfold slot at time
  have e : r ≠ s ∨ j ≠ k := by
    by_contra both
    push Not at both
    exact distinct (Prod.ext both.1 both.2)
  rcases e with hr | hj <;> omega

/-- Every physical gate on the edge can participate in the slot, in either orientation. -/
theorem disjoint_of_same_slot {n r j s k : ℕ} (h : Valid n r j) (q : Valid n s k)
    (distinct : (r,j) ≠ (s,k)) (time : slot n r j = slot n s k)
    (p g : Fin n × Fin n)
    (pedge : (p.1.val = j ∧ p.2.val = j+1) ∨ (p.2.val = j ∧ p.1.val = j+1))
    (gedge : (g.1.val = k ∧ g.2.val = k+1) ∨ (g.2.val = k ∧ g.1.val = k+1)) :
    lineDisjoint p g := by
  have sep := separated_of_same_slot h q distinct time
  unfold lineDisjoint
  rcases pedge with ⟨p₁,p₂⟩ | ⟨p₂,p₁⟩ <;>
    rcases gedge with ⟨g₁,g₂⟩ | ⟨g₂,g₁⟩ <;>
    rcases sep with l | r <;>
    exact ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩

end LineReduction.StairTiming

/- GlobalTiming -/
namespace LineReduction.GlobalTiming

inductive Side where
  | left
  | right
  deriving DecidableEq

/-- Distance is measured in edges away from the central edge. -/
inductive Edge where
  | side (s : Side) (d : ℕ)
  | center
  deriving DecidableEq

def width (l r : ℕ) : Side → ℕ
  | .left => l
  | .right => r

def Edge.distance : Edge → ℕ
  | .side _ d => d
  | .center => 0

def Edge.index (l : ℕ) : Edge → ℕ
  | .side .left d => l - 1 - d
  | .side .right d => l - 1 + d
  | .center => l - 1

def Edge.Valid (l r : ℕ) : Edge → Prop
  | .side s d => 0 < d ∧ d < width l r s
  | .center => 0 < l ∧ 0 < r

inductive Box where
  | inside (s : Side) (q d : ℕ)
  | joining (k : ℕ) (e : Edge)
  deriving DecidableEq

def Box.edge : Box → Edge
  | .inside s _ d => .side s d
  | .joining _ e => e

/-- The time here is chronological synthesis time. Smaller means earlier. -/
def Box.time : Box → ℕ
  | .inside _ q d => d - 1 - 2*q
  | .joining k e => 1 + k + e.distance

def Box.Valid (l r : ℕ) : Box → Prop
  | .inside s q d => 2*q + 1 ≤ d ∧ d < width l r s
  | .joining k (.side s d) => k % 2 = 0 ∧ 0 < d ∧ k+d < width l r s
  | .joining k .center => k % 2 = 0 ∧ k < l ∧ k < r

theorem Box.valid_edge {l r : ℕ} {b : Box} (h : b.Valid l r) : b.edge.Valid l r := by
  cases b with
  | inside s q d =>
    exact ⟨by have := h.1; omega, h.2⟩
  | joining k e =>
    cases e with
    | center => exact ⟨by have := h.2.1; omega, by have := h.2.2; omega⟩
    | side s d =>
      exact ⟨h.2.1, by have := h.2.2; omega⟩

theorem Box.time_le {l r : ℕ} {b : Box} (h : b.Valid l r) :
    b.time ≤ max l r := by
  cases b with
  | inside s q d =>
    have h' := h.2
    cases s <;> simp [width,Box.time] at h' ⊢ <;> omega
  | joining k e =>
    cases e with
    | center => simp [Box.time,Edge.distance]; have := h.2.1; omega
    | side s d =>
      have h' := h.2.2
      cases s <;> simp [width,Box.time,Edge.distance] at h' ⊢ <;> omega

/-- The order of potentially conflicting boxes in the unreordered synthesis
word. The left and right subwords may be concatenated arbitrarily. -/
def Box.Before : Box → Box → Prop
  | .inside s q d, .inside s' q' d' =>
    s ≠ s' ∨ q' < q ∨ (q = q' ∧ d < d')
  | .inside _ _ _, .joining _ _ => True
  | .joining _ _, .inside _ _ _ => False
  | .joining k e, .joining k' e' =>
    k < k' ∨
      (k = k' ∧ (e.distance < e'.distance ∨
        ∃ d d', (e = .side .left d ∧ e' = .side .right d') ∨
          (e = .side .right d ∧ e' = .side .left d')))

theorem side_disjoint {l r d d' : ℕ}
    (h : (Edge.side .left d).Valid l r) (h' : (Edge.side .right d').Valid l r) :
    ¬ StairTiming.Meet ((Edge.side .left d).index l) ((Edge.side .right d').index l) := by
  have p : 0 < d ∧ d < l := h
  have q : 0 < d' ∧ d' < r := h'
  simp only [StairTiming.Meet, Edge.index]
  omega

theorem meet_distance {l r : ℕ} {e e' : Edge}
    (h : e.Valid l r) (h' : e'.Valid l r)
    (overlap : StairTiming.Meet (e.index l) (e'.index l)) :
    e.distance ≤ e'.distance + 1 ∧ e'.distance ≤ e.distance + 1 := by
  rcases e with ⟨s,d⟩ | _ <;> rcases e' with ⟨s',d'⟩ | _
  · cases s <;> cases s' <;>
      simp only [Edge.Valid,width,Edge.index,Edge.distance,StairTiming.Meet] at * <;> omega
  · cases s <;>
      simp only [Edge.Valid,width,Edge.index,Edge.distance,StairTiming.Meet] at * <;> omega
  · cases s' <;>
      simp only [Edge.Valid,width,Edge.index,Edge.distance,StairTiming.Meet] at * <;> omega
  · simp [Edge.distance]

/-- Whenever two events share a physical wire, the clock preserves their
strict order in the synthesis word. -/
theorem ordered_time {l r : ℕ} {a b : Box}
    (ha : a.Valid l r) (hb : b.Valid l r) (ab : a.Before b)
    (overlap : StairTiming.Meet (a.edge.index l) (b.edge.index l)) :
    a.time < b.time := by
  have near := meet_distance (Box.valid_edge ha) (Box.valid_edge hb) overlap
  cases a with
  | inside s q d =>
    cases b with
    | inside s' q' d' =>
      change d ≤ d'+1 ∧ d' ≤ d+1 at near
      have va := ha.1
      have vb := hb.1
      rcases ab with different | earlier | ⟨same,distance⟩
      · have va' := Box.valid_edge ha
        have vb' := Box.valid_edge hb
        change (Edge.side s d).Valid l r at va'
        change (Edge.side s' d').Valid l r at vb'
        cases s <;> cases s' <;> simp_all [Box.edge,StairTiming.Meet,Edge.Valid,width,Edge.index] <;> omega
      · change d-1-2*q < d'-1-2*q'
        omega
      · change d-1-2*q < d'-1-2*q'
        omega
    | joining k e =>
      change d ≤ e.distance+1 ∧ e.distance ≤ d+1 at near
      have va := ha.1
      change d-1-2*q < 1+k+e.distance
      omega
  | joining k e =>
    cases b with
    | inside => exact ab.elim
    | joining k' e' =>
      have even (k : ℕ) (e : Edge) (h : (Box.joining k e).Valid l r) : k % 2 = 0 := by
        cases e <;> exact h.1
      have k₀ := even k e ha
      have k₁ := even k' e' hb
      change e.distance ≤ e'.distance+1 ∧ e'.distance ≤ e.distance+1 at near
      change 1+k+e.distance < 1+k'+e'.distance
      rcases ab with earlier | ⟨same,distance | ⟨d,d',⟨el,er⟩ | ⟨er,el⟩⟩⟩
      · omega
      · omega
      · have va := Box.valid_edge ha
        have vb := Box.valid_edge hb
        simp only [Box.edge] at va vb overlap
        simp only [el,er] at va vb overlap
        exact (side_disjoint va vb overlap).elim
      · have va := Box.valid_edge ha
        have vb := Box.valid_edge hb
        simp only [Box.edge,el,er] at va vb overlap
        exact (side_disjoint vb va ⟨overlap.2,overlap.1⟩).elim

theorem edge_vertices_in_range {l r : ℕ} (hl : 0 < l) (hr : 0 < r) (e : Edge)
    (h : e.Valid l r) : e.index l + 1 < l+r := by
  cases e with
  | center => simp only [Edge.index]; omega
  | side s d =>
    cases s <;> simp only [Edge.Valid,width,Edge.index] at h ⊢ <;> omega

theorem same_time_separated {l r : ℕ} {a b : Box}
    (ha : a.Valid l r) (hb : b.Valid l r) (ab : a.Before b) (eq : a.time = b.time) :
    a.edge.index l + 1 < b.edge.index l ∨ b.edge.index l + 1 < a.edge.index l := by
  by_contra sep
  have meet : StairTiming.Meet (a.edge.index l) (b.edge.index l) := by
    unfold StairTiming.Meet
    omega
  exact (ne_of_lt (ordered_time ha hb ab meet)) eq

/-- The chronological clock is inverted for the right fold used by
`execute`. The largest chronological time is the last box slot. -/
def Box.clock (l r : ℕ) (b : Box) : ℕ := max l r - b.time

theorem Box.clock_le (l r : ℕ) (b : Box) : b.clock l r ≤ max l r := by
  unfold Box.clock
  omega

theorem clock_strict {l r : ℕ} {a b : Box} (ha : a.Valid l r) (hb : b.Valid l r)
    (ab : a.Before b) (overlap : StairTiming.Meet (a.edge.index l) (b.edge.index l)) :
    b.clock l r < a.clock l r := by
  have hb' := Box.time_le hb
  have ht := ordered_time ha hb ab overlap
  simp only [Box.clock]
  omega

/-- Each primitive gate, including a one-wire phase, stays on the designated
edge. The support of a phase is represented by the same endpoint twice. -/
def OnEdge {N : ℕ} (p : Fin N × Fin N) (e : ℕ) : Prop :=
  (p.1.val = e ∨ p.1.val = e+1) ∧ (p.2.val = e ∨ p.2.val = e+1)

theorem onEdge_disjoint {N e f : ℕ} (p q : Fin N × Fin N) (hp : OnEdge p e)
    (hq : OnEdge q f) (sep : ¬ StairTiming.Meet e f) : lineDisjoint p q := by
  unfold StairTiming.Meet at sep
  obtain ⟨a,b⟩ := hp
  obtain ⟨c,d⟩ := hq
  unfold lineDisjoint
  constructor
  · intro h
    rcases a with a | a <;> rcases c with c | c <;> omega
  constructor
  · intro h
    rcases a with a | a <;> rcases d with d | d <;> omega
  constructor
  · intro h
    rcases b with b | b <;> rcases c with c | c <;> omega
  · intro h
    rcases b with b | b <;> rcases d with d | d <;> omega

theorem micro_disjoint {l r aSlot bSlot : ℕ} {a b : Box}
    (ha : a.Valid l r) (hb : b.Valid l r) (ab : b.Before a)
    (p q : Fin (l+r) × Fin (l+r)) (hp : OnEdge p (a.edge.index l))
    (hq : OnEdge q (b.edge.index l)) (am : aSlot < 4) (bm : bSlot < 4)
    (inv : 4*b.clock l r + bSlot ≤ 4*a.clock l r + aSlot) : lineDisjoint p q := by
  apply onEdge_disjoint p q hp hq
  intro meet
  have clockOrder := clock_strict hb ha ab ⟨meet.2,meet.1⟩
  omega

end LineReduction.GlobalTiming

/- DisjointPhase -/
open Matrix
namespace LineReduction
variable {n : ℕ}

theorem xor_fixes_edge (g h : Fin n × Fin n) (dis : lineDisjoint g h) :
    (xorGate g.1 g.2)ᵀ * edge h.1 h.2 * xorGate g.1 g.2 = edge h.1 h.2 := by
  obtain ⟨h1,h2,h3,h4⟩ := dis
  simp [edge, xorGate, transpose_single, Matrix.add_mul, Matrix.mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ h3,
    Matrix.single_mul_single_of_ne _ _ _ _ h4,
    Matrix.single_mul_single_of_ne _ _ _ _ h3.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ h4.symm]

theorem xor_fixes_edges (g : Fin n × Fin n) (hs : Matching n)
    (dis : ∀ h ∈ hs, lineDisjoint g h) :
    (xorGate g.1 g.2)ᵀ * edges hs * xorGate g.1 g.2 = edges hs := by
  induction hs with
  | nil => simp [edges]
  | cons h hs ih =>
    have z := xor_fixes_edge g h (dis h (by simp))
    have eq : edges (h::hs) = edge h.1 h.2 + edges hs := by simp [edges]
    rw [eq,Matrix.mul_add,Matrix.add_mul,z,ih (fun q hq => dis q (by simp [hq]))]

theorem xor_layer_fixes_edges (gs hs : Matching n)
    (dis : ∀ g ∈ gs, ∀ h ∈ hs, lineDisjoint g h) :
    (layerX gs)ᵀ * edges hs * layerX gs = edges hs := by
  induction gs with
  | nil => simp [layerX]
  | cons g gs ih =>
    have eq : layerX (g::gs) = xorGate g.1 g.2 * layerX gs := by simp [layerX]
    rw [eq,transpose_mul]
    calc
      _ = (layerX gs)ᵀ * ((xorGate g.1 g.2)ᵀ * edges hs * xorGate g.1 g.2) *
            layerX gs := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [xor_fixes_edges g hs (dis g (by simp))]
                  exact ih (fun p hp => dis p (by simp [hp]))

theorem commute_phase (gs hs : Matching n)
    (dis : ∀ g ∈ gs, ∀ h ∈ hs, lineDisjoint g h) (S : Square n) :
    (layerX gs)ᵀ * (edges hs + S) * layerX gs =
      edges hs + (layerX gs)ᵀ * S * layerX gs := by
  rw [Matrix.mul_add, Matrix.add_mul, xor_layer_fixes_edges gs hs dis]
end LineReduction

/- Mixed -/
open Matrix
namespace LineReduction
variable {n d : ℕ}

theorem fixed_cnot (s : Fin n → Bool) (c t : Fin n)
    (hc : s c = false) (ht : s t = false) :
    localSwap s * lineCnot c t * localSwap s = lineCnot c t := by
  conv_lhs =>
    rw [lineCnot, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_mul, Matrix.add_mul, localSwap_sq, swap_single, swap_single]
  simp [lineCnot, swapRows,hc,ht]

theorem conj_prod (s : Fin n → Bool) (g : Matching n) :
    localSwap s * (g.map (fun p => lineCnot p.1 p.2)).prod * localSwap s =
      (g.map (fun p => localSwap s * lineCnot p.1 p.2 * localSwap s)).prod := by
  induction g with
  | nil => simp [localSwap_sq]
  | cons p g ih =>
    simp only [List.map_cons,List.prod_cons,← ih]
    simp only [← Matrix.mul_assoc,
      Matrix.mul_assoc _ (localSwap s) (localSwap s),localSwap_sq,Matrix.mul_one]

theorem mixed_gate (g h : Matching n) (legal : Legal (h ++ g)) :
    lineSynthesizable 1 (shear (edges h) * linearGate (layerX g)) := by
  obtain ⟨hh,hg,sep⟩ := List.pairwise_append.mp legal.2
  let s : Fin n → Bool := fun i => decide (i ∈ h.map Prod.snd)
  have no (i : Fin n) (hi : ∀ p ∈ h, i ≠ p.2) : s i = false := by
    change decide (i ∈ h.map Prod.snd) = false
    simp only [decide_eq_false_iff_not,List.mem_map]
    rintro ⟨p,hp,eq⟩
    exact hi p hp eq.symm
  have phases (p : Fin n × Fin n) (hp : p ∈ h) : s p.1 = false ∧ s p.2 = true := by
    refine ⟨no _ ?_, decide_eq_true (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩
    intro q hq
    let : Std.Symm (@lineDisjoint n) :=
      ⟨fun _ _ e => ⟨e.1.symm,e.2.2.1.symm,e.2.1.symm,e.2.2.2.symm⟩⟩
    by_cases e : p = q
    · subst q
      have a := legal.1 p (List.mem_append_left _ hp)
      intro eq
      unfold lineAdjacent at a
      rw [eq] at a
      omega
    · exact (hh.forall hp hq e).2.1
  have xors (p : Fin n × Fin n) (hp : p ∈ g) :
      localSwap s * lineCnot p.1 p.2 * localSwap s = lineCnot p.1 p.2 :=
    fixed_cnot _ _ _ (no _ (fun q hq => (sep q hq p hp).2.2.1.symm))
      (no _ (fun q hq => (sep q hq p hp).2.2.2.symm))
  have write : localSwap s * (g.map (fun p => lineCnot p.1 p.2)).prod * localSwap s =
      linearGate (layerX g) := by
    rw [conj_prod, List.map_congr_left xors, layer_blocks g hg]
    rfl
  have all : localSwap s * ((h++g).map (fun p => lineCnot p.1 p.2)).prod * localSwap s =
      shear (edges h) * linearGate (layerX g) := by
    rw [← batch s h phases, ← write,List.map_append,List.prod_append]
    simp only [← Matrix.mul_assoc,
      Matrix.mul_assoc _ (localSwap s) (localSwap s),localSwap_sq,Matrix.mul_one]
  rw [← all]
  have hl := synth_local (localSwap_local s)
  have lay : lineCnotLayer (((h++g).map (fun p => lineCnot p.1 p.2)).prod) :=
    ⟨h++g,legal.1,legal.2,rfl⟩
  exact synth_mul (synth_mul hl (synth_layer lay)) hl

theorem mixed_ready (S : Square n) (h : Ready S d) (gs hs : Matching n)
    (legal : Legal (hs ++ gs)) :
    Ready (edges hs + (layerX gs)ᵀ * S * layerX gs) (1+d) := by
  obtain ⟨V,W,hv,hw,eq⟩ := h
  have lh := (List.pairwise_append.mp legal.2).2.1
  have sq := layerX_sq gs (fun p hp => legal.1 p (List.mem_append_right _ hp)) lh
  have ts := congrArg Matrix.transpose sq
  rw [transpose_mul,transpose_one] at ts
  refine ⟨_,linearGate (layerX gs)ᵀ * W, synth_mul (mixed_gate gs hs legal) hv,
    preserves_mul (linear_preserves _ ts) hw, ?_⟩
  rw [eq,← Matrix.mul_assoc _ (graph S), Matrix.mul_assoc (shear _) _ (graph S),
    linear_graph _ _ sq, ← Matrix.mul_assoc (shear _),shear_graph,Matrix.mul_assoc]

inductive MixedSchedule (n : ℕ) : Square n → ℕ → Prop where
  | start : MixedSchedule n 0 0
  | step {S : Square n} {k : ℕ} (h : MixedSchedule n S k)
      (gs hs : Matching n) (legal : Legal (hs ++ gs)) :
      MixedSchedule n (edges hs + (layerX gs)ᵀ * S * layerX gs) (k+1)
  | diag {S : Square n} {k : ℕ} (h : MixedSchedule n S k)
      (D : Square n) (hd : Dᵀ = D) (hz : ∀ i j, i ≠ j → D i j = 0) :
      MixedSchedule n (D + S) k

theorem MixedSchedule.compile {S : Square n} (h : MixedSchedule n S d) :
    Ready S d := by
  induction h with
  | start => exact empty_graph n 0
  | step _ _ _ legal ih =>
    rw [Nat.add_comm]
    exact mixed_ready _ ih _ _ legal
  | diag _ _ hd hz ih => exact add_diagonal ih hd hz
end LineReduction

/- Fuse -/
open Matrix
namespace LineReduction
variable {n d : ℕ}

/-- The action on a graph phase matrix of a mixed layer. -/
def layerAction (xor phase : Matching n) (S : Square n) : Square n :=
  edges phase + (layerX xor)ᵀ * S * layerX xor

theorem layerX_append (g h : Matching n) :
    layerX (g ++ h) = layerX g * layerX h := by
  simp [layerX]

theorem edges_append (g h : Matching n) :
    edges (g ++ h) = edges g + edges h := by
  simp [edges]

theorem disjoint_symm {p q : Fin n × Fin n} (d : lineDisjoint p q) :
    lineDisjoint q p :=
  ⟨d.1.symm,d.2.2.1.symm,d.2.1.symm,d.2.2.2.symm⟩

theorem xor_layer_comm {g h : Matching n}
    (cross : ∀ p ∈ g, ∀ q ∈ h, lineDisjoint p q) :
    layerX g * layerX h = layerX h * layerX g := by
  induction g with
  | nil => simp [layerX]
  | cons p g ih =>
    have t := xorGate_layer_comm p h (cross p (by simp))
    have e := ih (fun q hq => cross q (by simp [hq]))
    have eq : layerX (p::g) = xorGate p.1 p.2 * layerX g := by simp [layerX]
    rw [eq, Matrix.mul_assoc, e, ← Matrix.mul_assoc, t, Matrix.mul_assoc]

theorem layerAction_merge (g h p q : Matching n)
    (cross : ∀ x ∈ h, ∀ y ∈ p, lineDisjoint x y) (S : Square n) :
    layerAction h q (layerAction g p S) = layerAction (g ++ h) (p ++ q) S := by
  unfold layerAction
  rw [commute_phase h p cross, edges_append, layerX_append, transpose_mul]
  simp only [Matrix.mul_assoc]
  ac_rfl

theorem layerAction_comm (g h p q : Matching n)
    (cross : ∀ x ∈ p ++ g, ∀ y ∈ q ++ h, lineDisjoint x y) (S : Square n) :
    layerAction h q (layerAction g p S) = layerAction g p (layerAction h q S) := by
  have pq x hx y hy := cross x (List.mem_append_left g hx) y (List.mem_append_left h hy)
  have ph x hx y hy := cross x (List.mem_append_left g hx) y (List.mem_append_right q hy)
  have gq x hx y hy := cross x (List.mem_append_right p hx) y (List.mem_append_left h hy)
  have gh x hx y hy := cross x (List.mem_append_right p hx) y (List.mem_append_right q hy)
  rw [layerAction_merge _ _ _ _ (fun x hx y hy => disjoint_symm (ph y hy x hx)),
    layerAction_merge _ _ _ _ gq]
  simp only [layerAction, layerX_append, edges_append, xor_layer_comm gh, add_comm (edges p)]

theorem merge_legal (g h p q : Matching n)
    (l : Legal (p ++ g)) (r : Legal (q ++ h))
    (cross : ∀ x ∈ p ++ g, ∀ y ∈ q ++ h, lineDisjoint x y) :
    Legal ((p ++ q) ++ (g ++ h)) := by
  have ⟨lp,lg,lpg⟩ := List.pairwise_append.mp l.2
  have ⟨rq,rh,rqh⟩ := List.pairwise_append.mp r.2
  refine ⟨?_, List.pairwise_append.mpr ⟨?_,?_,?_⟩⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hp | hq) | (hg | hh)
    · exact l.1 x (by simp [hp])
    · exact r.1 x (by simp [hq])
    · exact l.1 x (by simp [hg])
    · exact r.1 x (by simp [hh])
  · exact List.pairwise_append.mpr ⟨lp,rq,fun x hx y hy => cross x (by simp [hx]) y (by simp [hy])⟩
  · exact List.pairwise_append.mpr ⟨lg,rh,fun x hx y hy => cross x (by simp [hx]) y (by simp [hy])⟩
  · intro x hx y hy
    rcases List.mem_append.mp hx with hp | hq <;> rcases List.mem_append.mp hy with hg | hh
    · exact lpg x hp y hg
    · exact cross x (by simp [hp]) y (by simp [hh])
    · exact disjoint_symm (cross y (by simp [hg]) x (by simp [hq]))
    · exact rqh x hq y hh

theorem fuse_ready {S : Square n} (r : Ready S d) (g h p q : Matching n)
    (lg : Legal (p ++ g)) (lh : Legal (q ++ h))
    (cross : ∀ x ∈ p ++ g, ∀ y ∈ q ++ h, lineDisjoint x y) :
    Ready (layerAction h q (layerAction g p S)) (1+d) := by
  rw [layerAction_merge _ _ _ _ (fun x hx y hy =>
    disjoint_symm (cross y (by simp [hy]) x (by simp [hx])))]
  exact mixed_ready S r _ _ (merge_legal g h p q lg lh cross)
end LineReduction

/- Reorder -/
namespace LineReduction
variable {α β : Type*}

def execute (f : α → β → β) (ops : List α) (x : β) : β :=
  ops.foldr f x

theorem insert_execute (time : α → ℕ) (f : α → β → β)
    (a : α) (l : List α)
    (comm : ∀ b ∈ l, time b < time a → ∀ x, f a (f b x) = f b (f a x)) (x : β) :
    execute f (l.orderedInsert (fun a b => time a ≤ time b) a) x = f a (execute f l x) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases e : time a ≤ time b
    · rw [List.orderedInsert_cons, ite_eq_left e]
      rfl
    · rw [List.orderedInsert_cons, ite_eq_right e]
      change f b (execute f (l.orderedInsert _ a) x) = f a (f b (execute f l x))
      rw [ih (fun q hq => comm q (List.mem_cons_of_mem _ hq)),
        comm b List.mem_cons_self (Nat.lt_of_not_ge e)]

theorem order_execute (time : α → ℕ) (f : α → β → β)
    (l : List α)
    (comm : l.Pairwise fun a b =>
      time b < time a → ∀ x, f a (f b x) = f b (f a x)) (x : β) :
    execute f (l.insertionSort (fun a b => time a ≤ time b)) x = execute f l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h, tail⟩ := List.pairwise_cons.mp comm
    rw [List.insertionSort_cons, insert_execute time f a _ (fun b hb => h b ((List.mem_insertionSort _).mp hb)), ih tail]
    rfl

structure TimedGate (n : ℕ) where
  slot : ℕ
  wire : Fin n × Fin n
  xor : Bool

def TimedGate.action {n : ℕ} (g : TimedGate n) : Square n → Square n :=
  if g.xor then layerAction [g.wire] [] else layerAction [] [g.wire]

theorem TimedGate.comm {n : ℕ} (a b : TimedGate n) (hd : lineDisjoint a.wire b.wire) (S : Square n) :
    a.action (b.action S) = b.action (a.action S) := by
  unfold TimedGate.action
  cases a.xor <;> cases b.xor <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    apply layerAction_comm <;> simpa using disjoint_symm hd

theorem reorder_gates {n : ℕ} (ops : List (TimedGate n))
    (hc : ops.Pairwise fun a b => b.slot < a.slot → lineDisjoint a.wire b.wire)
    (S : Square n) :
    execute TimedGate.action (ops.insertionSort (fun a b => a.slot ≤ b.slot)) S =
      execute TimedGate.action ops S := by
  exact order_execute TimedGate.slot TimedGate.action ops (hc.imp fun {_ _} h e x =>
    TimedGate.comm _ _ (h e) x) S
end LineReduction

/- Bucket -/
open Matrix
namespace LineReduction
variable {n : ℕ}

def xorPart (ops : List (TimedGate n)) : Matching n :=
  (ops.filter (fun g => g.xor)).map TimedGate.wire

def phasePart (ops : List (TimedGate n)) : Matching n :=
  (ops.filter (fun g => !g.xor)).map TimedGate.wire

theorem bucket_action (ops : List (TimedGate n))
    (hd : ops.Pairwise fun a b => lineDisjoint a.wire b.wire)
    (ha : ∀ a ∈ ops, lineAdjacent a.wire.1 a.wire.2) :
    Legal (phasePart ops ++ xorPart ops) ∧
      ∀ S, execute TimedGate.action ops S =
        layerAction (xorPart ops) (phasePart ops) S := by
  induction ops with
  | nil => exact ⟨by simp [phasePart,xorPart,Legal],by simp [execute,layerAction,phasePart,xorPart,layerX,edges]⟩
  | cons a ops ih =>
    obtain ⟨h,ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨legal,eq⟩ := ih ht (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    let g := xorPart ops
    let p := phasePart ops
    have dis (x : Fin n × Fin n) (hx : x ∈ p ++ g) : lineDisjoint a.wire x := by
      rcases List.mem_append.mp hx with hp | hg
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
        exact h b (List.mem_filter.mp hb).1
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
        exact h b (List.mem_filter.mp hb).1
    have single : Legal [a.wire] := ⟨fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      exact ha a List.mem_cons_self, by simp⟩
    cases hx : a.xor
    · have e₁ : xorPart (a::ops) = g := by simp [xorPart,g,hx]
      have e₂ : phasePart (a::ops) = a.wire :: p := by simp [phasePart,p,hx]
      rw [e₁,e₂]
      have step := merge_legal [] g [a.wire] p single legal (by
        intro x hx y hy
        obtain rfl : x = a.wire := by simpa using hx
        exact dis y hy)
      refine ⟨step,fun S => ?_⟩
      change a.action (execute TimedGate.action ops S) = _
      simp only [eq, TimedGate.action, hx, Bool.false_eq_true, ite_false]
      rw [
        layerAction_comm g [] p [a.wire] (by
          intro x hx y hy
          obtain rfl : y = a.wire := by simpa using hy
          exact disjoint_symm (dis x hx)),
        layerAction_merge [] g [a.wire] p (by
          intro x hx y hy
          obtain rfl := List.mem_singleton.mp hy
          exact disjoint_symm (dis x (List.mem_append_right _ hx)))]
      rfl
    · have e₁ : xorPart (a::ops) = a.wire :: g := by simp [xorPart,g,hx]
      have e₂ : phasePart (a::ops) = p := by simp [phasePart,p,hx]
      rw [e₁,e₂]
      have step := merge_legal [a.wire] g [] p single legal (by
        intro x hx y hy
        obtain rfl : x = a.wire := by simpa using hx
        exact dis y hy)
      refine ⟨step,fun S => ?_⟩
      change a.action (execute TimedGate.action ops S) = _
      simp only [eq, TimedGate.action, hx, ite_true]
      rw [
        layerAction_comm g [a.wire] p [] (by
          intro x hx y hy
          obtain rfl : y = a.wire := by simpa using hy
          exact disjoint_symm (dis x hx)),
        layerAction_merge [a.wire] g [] p (by simp)]
      rfl

theorem bucket_ready (ops : List (TimedGate n))
    (hd : ops.Pairwise fun a b => lineDisjoint a.wire b.wire)
    (ha : ∀ a ∈ ops, lineAdjacent a.wire.1 a.wire.2)
    {S : Square n} {d : ℕ} (ready : Ready S d) :
    Ready (execute TimedGate.action ops S) (1+d) := by
  obtain ⟨leg,eq⟩ := bucket_action ops hd ha
  rw [eq]
  exact mixed_ready S ready _ _ leg
end LineReduction

/- FreePhase -/
open Matrix
namespace LineReduction
variable {n : ℕ}

theorem xor_fixes_diag (g : Fin n × Fin n) (i : Fin n) (x : ZMod 2)
    (hi : g.2 ≠ i) :
    (xorGate g.1 g.2)ᵀ * single i i x * xorGate g.1 g.2 = (single i i x : Square n) := by
  simp [xorGate, transpose_single, Matrix.add_mul, Matrix.mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ hi,
    Matrix.single_mul_single_of_ne _ _ _ _ hi.symm]

inductive BoxOp (n : ℕ) where
  | gate (g : TimedGate n)
  | diag (slot : ℕ) (i : Fin n) (x : ZMod 2)

def BoxOp.time : BoxOp n → ℕ
  | .gate g => g.slot
  | .diag t _ _ => t

def BoxOp.support : BoxOp n → Fin n × Fin n
  | .gate g => g.wire
  | .diag _ i _ => (i,i)

def BoxOp.action : BoxOp n → Square n → Square n
  | .gate g => g.action
  | .diag _ i x => fun S => single i i x + S

theorem gate_diag (g : TimedGate n) (i : Fin n) (x : ZMod 2)
    (h : g.wire.2 ≠ i) (S : Square n) :
    g.action (single i i x + S) = single i i x + g.action S := by
  unfold TimedGate.action
  cases hg : g.xor
  · simp only [Bool.false_eq_true,ite_false,layerAction,layerX,List.map_nil,
      List.prod_nil,transpose_one,Matrix.one_mul,Matrix.mul_one]
    ac_rfl
  · simp only [ite_true,layerAction,layerX,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Matrix.mul_one,edges,List.sum_nil,zero_add]
    rw [Matrix.mul_add,Matrix.add_mul,xor_fixes_diag g.wire i x h]

theorem op_disjoint_comm (a b : BoxOp n) (h : lineDisjoint a.support b.support) (S : Square n) :
    a.action (b.action S) = b.action (a.action S) := by
  cases a with
  | gate a =>
    cases b with
    | gate b => exact TimedGate.comm a b h S
    | diag _ i x => exact gate_diag a i x h.2.2.1 S
  | diag _ i x =>
    cases b with
    | gate b => exact (gate_diag b i x h.2.1.symm S).symm
    | diag _ j y =>
      simp only [BoxOp.action]
      ac_rfl

theorem reorder_box_ops (ops : List (BoxOp n))
    (h : ops.Pairwise fun a b => b.time < a.time → lineDisjoint a.support b.support)
    (S : Square n) :
    execute BoxOp.action (ops.insertionSort (fun a b => a.time ≤ b.time)) S =
      execute BoxOp.action ops S :=
  order_execute BoxOp.time BoxOp.action ops
    (h.imp fun {_ _} c o x => op_disjoint_comm _ _ (c o) x) S
end LineReduction

/- OpBucket -/
open Matrix
namespace LineReduction
variable {n : ℕ}

def gateOps : List (BoxOp n) → List (TimedGate n)
  | [] => []
  | .gate g :: ops => g :: gateOps ops
  | .diag _ _ _ :: ops => gateOps ops

def diagOps : List (BoxOp n) → Square n
  | [] => 0
  | .gate _ :: ops => diagOps ops
  | .diag _ i x :: ops => single i i x + diagOps ops

theorem ops_symm (ops : List (BoxOp n)) : (diagOps ops)ᵀ = diagOps ops := by
  induction ops with
  | nil => simp [diagOps]
  | cons a ops ih => cases a <;> simp [diagOps,ih]

theorem ops_diagonal (ops : List (BoxOp n)) (i j : Fin n) (h : i ≠ j) :
    diagOps ops i j = 0 := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    cases a with
    | gate => exact ih
    | diag t k x =>
      have e : ¬ k = i ∨ ¬ k = j := by
        by_cases hki : k = i
        · right; exact fun hkj => h (hki.symm.trans hkj)
        · exact Or.inl hki
      simp [diagOps,Matrix.single_apply,ih]
      intro hki hkj
      exact (h (hki.symm.trans hkj)).elim

theorem mem_gateOps (a : TimedGate n) (ops : List (BoxOp n)) :
    a ∈ gateOps ops ↔ BoxOp.gate a ∈ ops := by
  induction ops with
  | nil => simp [gateOps]
  | cons x ops ih => cases x <;> simp [gateOps, ih]

theorem gate_diagOps (g : TimedGate n) (ops : List (BoxOp n))
    (dis : ∀ b ∈ ops, lineDisjoint g.wire b.support) (S : Square n) :
    g.action (diagOps ops + S) = diagOps ops + g.action S := by
  induction ops with
  | nil => simp [diagOps]
  | cons a ops ih =>
    have tail := ih (fun b hb => dis b (List.mem_cons_of_mem _ hb))
    cases a with
    | gate => exact tail
    | diag _ i x =>
      have h := (dis _ List.mem_cons_self).2.2.1
      change g.action ((single i i x + diagOps ops) + S) =
        (single i i x + diagOps ops) + g.action S
      rw [add_assoc, gate_diag g i x h, tail, ← add_assoc]

theorem execute_ops (ops : List (BoxOp n))
    (dis : ops.Pairwise fun a b => lineDisjoint a.support b.support) (S : Square n) :
    execute BoxOp.action ops S =
      diagOps ops + execute TimedGate.action (gateOps ops) S := by
  induction ops with
  | nil => simp [execute, diagOps, gateOps]
  | cons a ops ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp dis
    change a.action (execute BoxOp.action ops S) = _
    rw [ih ht]
    cases a with
    | gate g =>
      change g.action (diagOps ops + execute TimedGate.action (gateOps ops) S) = _
      rw [gate_diagOps g ops hd]
      rfl
    | diag t i x => exact (add_assoc _ _ _).symm

theorem op_bucket_ready (ops : List (BoxOp n))
    (dis : ops.Pairwise fun a b => lineDisjoint a.support b.support)
    (adj : ∀ g : TimedGate n, BoxOp.gate g ∈ ops → lineAdjacent g.wire.1 g.wire.2)
    {S : Square n} {d : ℕ} (r : Ready S d) :
    Ready (execute BoxOp.action ops S) (1+d) := by
  have gateDis : (gateOps ops).Pairwise fun a b => lineDisjoint a.wire b.wire := by
    clear adj r
    induction ops with
    | nil => exact List.Pairwise.nil
    | cons a ops ih =>
      obtain ⟨hd,ht⟩ := List.pairwise_cons.mp dis
      cases a with
      | diag => exact ih ht
      | gate a =>
        refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih ht⟩
        exact hd (.gate b) ((mem_gateOps _ _).mp hb)
  have gateAdj a ha := adj a ((mem_gateOps _ _).mp ha)
  rw [execute_ops ops dis]
  exact add_diagonal (bucket_ready _ gateDis gateAdj r) (ops_symm _) (ops_diagonal _)
end LineReduction

/- Stair -/
open Matrix
namespace LineReduction
variable {n : ℕ}

/-- Each box sends the left entry into the right one once.
An optional reverse XOR can occur on either side of this gate. -/
inductive StairBox where
  | plain
  | before
  | after
  deriving DecidableEq

def boxX (a b : Fin n) : StairBox → Square n
  | .plain => xorGate a b
  | .before => xorGate a b * xorGate b a
  | .after => xorGate b a * xorGate a b

/-- The first k adjacent boxes act in increasing order, starting at wire zero.
We multiply column vectors on the left. -/
inductive StairPath (n : ℕ) : ℕ → Square n → Prop where
  | start : StairPath n 0 1
  | step {k : ℕ} {A : Square n} (prev : StairPath n k A) (a b : Fin n)
      (lo : a.val = k) (hi : b.val = k + 1) (box : StairBox) :
      StairPath n (k+1) (boxX a b box * A)

theorem xor_entry (c t : Fin n) (v : Fin n → ZMod 2) (i : Fin n) :
    (xorGate c t *ᵥ v) i = v i + if i = t then v c else 0 := by
  simp [xorGate, add_mulVec, single_mulVec, Function.update_apply]

theorem box_choice (a b : Fin n) (ne : a ≠ b) (v : Fin n → ZMod 2) :
    ∃ box, (boxX a b box *ᵥ v) a = 0 := by
  by_cases ha : v a = 0
  · exact ⟨.plain, by simp [boxX, xor_entry, ne, ha]⟩
  by_cases hb : v b = 0
  · exact ⟨.after, by simp [boxX, ← mulVec_mulVec, xor_entry, hb, ne,
      CharTwo.add_self_eq_zero]⟩
  have bit : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  exact ⟨.before, by simp [boxX, ← mulVec_mulVec, xor_entry, ne, bit _ ha, bit _ hb,
    CharTwo.add_self_eq_zero]⟩

theorem box_other (a b : Fin n) (v : Fin n → ZMod 2) (i : Fin n)
    (ha : i ≠ a) (hb : i ≠ b) (box : StairBox) :
    (boxX a b box *ᵥ v) i = v i := by
  cases box <;> simp [boxX, ← mulVec_mulVec, xor_entry, ha, hb]

theorem staircase_prefix (v : Fin n → ZMod 2) (k : ℕ) (hk : k ≤ n - 1) :
    ∃ A : Square n, StairPath n k A ∧ ∀ i : Fin n, i.val < k → (A *ᵥ v) i = 0 := by
  induction k with
  | zero => exact ⟨1, .start, by simp⟩
  | succ k ih =>
    obtain ⟨A, path, zero⟩ := ih (by omega)
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k+1, by omega⟩
    have av : a.val = k := rfl
    have bv : b.val = k+1 := rfl
    obtain ⟨box, hbox⟩ := box_choice a b (by omega) (A *ᵥ v)
    refine ⟨_, .step path a b av bv box, ?_⟩
    intro i hi
    rw [← mulVec_mulVec]
    by_cases h : i = a
    · rwa [h]
    rw [box_other _ _ _ _ h (by omega), zero i (by omega)]

theorem staircase_column (v : Fin n → ZMod 2) :
    ∃ A : Square n, StairPath n (n - 1) A ∧
      ∀ i : Fin n, i.val + 1 < n → (A *ᵥ v) i = 0 := by
  obtain ⟨A, hA, hz⟩ := staircase_prefix v (n-1) le_rfl
  exact ⟨A, hA, fun i hi => hz i (by omega)⟩

theorem staircase_row (v : Fin n → ZMod 2) :
    ∃ A : Square n, StairPath n (n - 1) A ∧
      ∀ i : Fin n, i.val + 1 < n → (v ᵥ* Aᵀ) i = 0 := by
  obtain ⟨A, hA, hz⟩ := staircase_column v
  exact ⟨A, hA, fun i hi => by rw [vecMul_transpose]; exact hz i hi⟩

end LineReduction

/- StairSchedule -/
open Matrix
namespace LineReduction
variable {n d : ℕ}

/-- Row XOR acts on the left, but a physical XOR acts on the right.
The tableau layer consequently swaps the gate endpoints. -/
def attainable (A : Square n) (k : ℕ) : Prop :=
  ∀ S : Square n, ∀ t : ℕ,
    (Schedule S t → Schedule (A * S * Aᵀ) (t+k)) ∧
    (Schedule (A * S * Aᵀ) t → Schedule S (t+k))

theorem attainable_mul {A B : Square n} {j k : ℕ}
    (ha : attainable A j) (hb : attainable B k) : attainable (A * B) (j+k) := by
  intro S t
  have e : A * B * S * (A * B)ᵀ = A * (B * S * Bᵀ) * Aᵀ := by
    simp [transpose_mul, Matrix.mul_assoc]
  rw [e]
  constructor
  · intro h
    rw [Nat.add_comm j k, ← Nat.add_assoc]
    exact (ha _ _).1 ((hb _ _).1 h)
  · intro h
    rw [← Nat.add_assoc]
    exact (hb _ _).2 ((ha _ _).2 h)

theorem attainable_xor (a b : Fin n) (adj : lineAdjacent a b) :
    attainable (xorGate a b) 1 := by
  have layer : Legal [(b,a)] := by
    refine ⟨?_, by simp⟩
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact adj.symm
  have gate : layerX [(b,a)] = (xorGate a b)ᵀ := by
    simp [layerX, xorGate, transpose_single]
  have step (S : Square n) (t : ℕ) (h : Schedule S t) :
      Schedule (xorGate a b * S * (xorGate a b)ᵀ) (t+1) := by
    simpa only [gate, transpose_transpose] using h.xor _ layer
  intro S t
  refine ⟨step S t, ?_⟩
  intro h
  have twice : (xorGate a b)ᵀ * (xorGate a b)ᵀ = 1 := by
    rw [← transpose_mul, xorGate_sq a b adj, transpose_one]
  have e := step _ _ h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, xorGate_sq a b adj,
    Matrix.one_mul, Matrix.mul_assoc, twice, Matrix.mul_one] at e
  exact e

theorem attainable_box (a b : Fin n) (adj : lineAdjacent a b) (box : StairBox) :
    ∃ k ≤ 2, attainable (boxX a b box) k := by
  have ab := attainable_xor a b adj
  have ba := attainable_xor b a adj.symm
  cases box with
  | plain => exact ⟨1, by decide, ab⟩
  | before => exact ⟨2, le_rfl, attainable_mul ab ba⟩
  | after => exact ⟨2, le_rfl, attainable_mul ba ab⟩

theorem StairPath.attainable {k : ℕ} {A : Square n} (h : StairPath n k A) :
    ∃ cost ≤ 2 * k, LineReduction.attainable A cost := by
  induction h with
  | start =>
    refine ⟨0, by simp, ?_⟩
    intro S t
    simp
  | step _ a b lo hi box ih =>
    obtain ⟨c,hc,e⟩ := ih
    obtain ⟨q,hq,f⟩ := attainable_box a b (Or.inl (by omega)) box
    exact ⟨q+c, by omega, attainable_mul f e⟩

end LineReduction

/- StairPhase -/
open Matrix
namespace LineReduction
variable {n : ℕ}

/-- The residual phase is absorbed into the inverse circuit. -/
def phaseBack (A E : Square n) (cost : ℕ) : Prop :=
  ∀ S : Square n, ∀ t : ℕ,
    Schedule (A * S * Aᵀ + E) t → Schedule S (t + cost)

/-- A free diagonal inserted immediately before the last XOR in the box. -/
def boxCorrection (a b : Fin n) (x : ZMod 2) : Square n :=
  single a a x + single a b x + (single b a x + single b b x)

theorem boxCorrection_symm (a b : Fin n) (x : ZMod 2) :
    boxCorrection a b x = boxCorrection b a x := by
  unfold boxCorrection
  ac_rfl

theorem boxCorrection_transpose (a b : Fin n) (x : ZMod 2) :
    (boxCorrection a b x)ᵀ = boxCorrection a b x := by
  simp only [boxCorrection, transpose_add, transpose_single]
  ac_rfl

theorem boxCorrection_diag (a b : Fin n) (x : ZMod 2) :
    boxCorrection a b x = xorGate a b * single a a x * (xorGate a b)ᵀ := by
  simp [boxCorrection, xorGate, Matrix.add_mul, Matrix.mul_add, single_mul_single_same,
    transpose_single, add_add_add_comm]

theorem phaseBack_xor (a b : Fin n) (adj : lineAdjacent a b) (x : ZMod 2) :
    phaseBack (xorGate a b) (boxCorrection a b x) 1 := by
  intro S t h
  have e : xorGate a b * S * (xorGate a b)ᵀ + boxCorrection a b x =
      xorGate a b * (single a a x + S) * (xorGate a b)ᵀ := by
    rw [boxCorrection_diag, add_comm, Matrix.mul_add, Matrix.add_mul]
  rw [e] at h
  have h' := (attainable_xor a b adj _ _).2 h
  have h'' := h'.diag (single a a x) (by simp [transpose_single]) (by
    intro i j ne
    simp [single_apply]
    intro l r
    exact (ne (l.symm.trans r)).elim)
  have canc : (single a a x + single a a x : Square n) = 0 := by
    ext i j
    exact CharTwo.add_self_eq_zero _
  rw [← add_assoc, canc, zero_add] at h''
  exact h''

theorem phaseBack_merge {A B E : Square n} {k : ℕ}
    (ha : phaseBack A E 1) (hb : attainable B k) :
    phaseBack (A * B) E (1+k) := by
  intro S t h
  have e : A * B * S * (A * B)ᵀ = A * (B * S * Bᵀ) * Aᵀ := by
    simp [transpose_mul, Matrix.mul_assoc]
  rw [e] at h
  rw [← Nat.add_assoc]
  exact (hb _ _).2 (ha _ _ h)

theorem phaseBack_box (a b : Fin n) (adj : lineAdjacent a b) (box : StairBox)
    (x : ZMod 2) : ∃ k ≤ 2, phaseBack (boxX a b box) (boxCorrection a b x) k := by
  have ab := phaseBack_xor a b adj x
  have ba := phaseBack_xor b a adj.symm x
  cases box with
  | plain => exact ⟨1, by decide, ab⟩
  | before => exact ⟨2, le_rfl, phaseBack_merge ab (attainable_xor b a adj.symm)⟩
  | after =>
    rw [boxCorrection_symm]
    exact ⟨2, le_rfl, phaseBack_merge ba (attainable_xor a b adj)⟩

theorem phaseBack_mul {A B E F : Square n} {j k : ℕ}
    (ha : phaseBack A E j) (hb : phaseBack B F k) :
    phaseBack (A * B) (A * F * Aᵀ + E) (j+k) := by
  intro S t h
  have e : A * B * S * (A * B)ᵀ + (A * F * Aᵀ + E) =
      A * (B * S * Bᵀ + F) * Aᵀ + E := by
    simp [transpose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, add_assoc]
  rw [e] at h
  rw [← Nat.add_assoc]
  exact hb S _ (ha _ _ h)

theorem xor_row (a b : Fin n) (E : Square n) (i j : Fin n) :
    (xorGate a b * E) i j = E i j + if i = b then E a j else 0 := by
  by_cases h : i = b
  · subst i
    simp [xorGate, Matrix.add_mul, single_mul_apply_same]
  · simp [xorGate, Matrix.add_mul, single_mul_apply_of_ne _ _ _ _ _ h E, h]

theorem box_row (a b : Fin n) (ne : a ≠ b) (E : Square n)
    (zero : ∀ i, E b i = 0) (j : Fin n) (box : StairBox) :
    (boxX a b box * E) b j = E a j := by
  cases box <;> simp [boxX, Matrix.mul_assoc, xor_row, ne.symm, zero]

theorem box_frozen (a b : Fin n) (E : Square n) (i : Fin n)
    (ha : i ≠ a) (hb : i ≠ b) (j : Fin n) (box : StairBox) :
    (boxX a b box * E) i j = E i j := by
  cases box <;> simp [boxX, Matrix.mul_assoc, xor_row, ha, hb]

theorem box_fixed_col (a b : Fin n) (E : Square n) (j : Fin n)
    (ha : j ≠ a) (hb : j ≠ b) (i : Fin n) (box : StairBox) :
    (E * (boxX a b box)ᵀ) i j = E i j := by
  have eq := box_frozen a b Eᵀ j ha hb i box
  change ((boxX a b box * Eᵀ)ᵀ) i j = E i j at eq
  rw [transpose_mul, transpose_transpose] at eq
  exact eq

/-- The prefix can adjust the exposed row freely, with all later
rows and columns unaffected. The extra phases cost no XOR layers. -/
theorem StairPath.phase {k : ℕ} {A : Square n} (path : StairPath n k A)
    (v : Fin n → ZMod 2) :
    ∃ (E : Square n) (cost : ℕ), cost ≤ 2*k ∧ phaseBack A E cost ∧ Eᵀ = E ∧
      (∀ i j : Fin n, k < i.val → E i j = 0) ∧
      ∀ a i : Fin n, a.val = k → i.val < k → E a i = v i := by
  induction path with
  | start =>
    refine ⟨0,0,le_rfl,?_,by simp,by simp,by simp⟩
    intro S t h
    simpa using h
  | @step k A path a b lo hi box ih =>
    obtain ⟨E,c,hc,back,sym,out,control⟩ := ih
    let B := boxX a b box
    let U := B * E * Bᵀ
    let x := v a - U b a
    obtain ⟨q,hq,action⟩ := phaseBack_box a b (Or.inl (by omega)) box x
    refine ⟨U + boxCorrection a b x,q+c,by omega,phaseBack_mul action back,?_,?_,?_⟩
    · simp [U, transpose_mul, sym, boxCorrection_transpose, Matrix.mul_assoc]
    · intro i j hi'
      have ia : i ≠ a := by omega
      have ib : i ≠ b := by omega
      have z : (B * E) i = 0 := by
        funext r
        exact (box_frozen a b E i ia ib r box).trans (out i r (by omega))
      have zu : U i j = 0 := by
        unfold U
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro r _
        rw [show (B * E) i r = 0 from congrFun z r, zero_mul]
      simp [zu, boxCorrection, ia.symm, ib.symm]
    · intro r i er ei
      have rb : r = b := by omega
      subst r
      by_cases e : i = a
      · subst i
        have ne : a ≠ b := by omega
        simp [boxCorrection, ne, ne.symm, x]
      have ib : i ≠ b := by omega
      have ze : ∀ j, E b j = 0 := fun j => out b j (by omega)
      have u : U b i = v i := by
        unfold U B
        rw [box_fixed_col _ _ _ _ e ib, box_row _ _ (by omega) E ze, control a i lo (by omega)]
      simp [u, boxCorrection, Ne.symm e, ib.symm]

/-- For symmetric input, isolate the right endpoint when moving back
through the boxes. This is the reversed support-elimination step. -/
theorem StairPath.isolate {k : ℕ} {A : Square n} (path : StairPath n k A)
    (S : Square n) (hs : Sᵀ = S) :
    ∃ (T : Square n) (cost : ℕ), cost ≤ 2*k ∧ Tᵀ = T ∧
      (∀ a i : Fin n, a.val = k → i.val < k → T a i = 0) ∧
      (∀ a j : Fin n, k < a.val → T a j = (A * S * Aᵀ) a j) ∧
      ∀ t, Schedule T t → Schedule S (t+cost) := by
  let U := A * S * Aᵀ
  let v : Fin n → ZMod 2 := fun i => ∑ a, if a.val = k then U a i else 0
  obtain ⟨E,c,hc,back,sym,out,control⟩ := path.phase v
  refine ⟨U + E,c,hc,?_,?_,?_,back S⟩
  · simp [U, transpose_mul, hs, sym, Matrix.mul_assoc]
  · intro a i ha hi
    have e : v i = U a i := by
      unfold v
      rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro b _ ne
        simp [show b.val ≠ k by omega]
      · simp
    rw [Matrix.add_apply, control a i ha hi, e, CharTwo.add_self_eq_zero]
  · intro a j ha
    rw [Matrix.add_apply, out a j ha, add_zero]

end LineReduction

/- BoxWord -/
open Matrix
namespace LineReduction
variable {n : ℕ}

def rowOp (t : ℕ) (a b : Fin n) : BoxOp n := .gate ⟨t,(b,a),true⟩

theorem rowOp_action (t : ℕ) (a b : Fin n) (S : Square n) :
    (rowOp t a b).action S = xorGate a b * S * (xorGate a b)ᵀ := by
  simp [rowOp, BoxOp.action,TimedGate.action,layerAction,edges,layerX,xorGate,transpose_single]

theorem rowOp_inv (t : ℕ) (a b : Fin n) (adj : lineAdjacent a b) (S : Square n) :
    (rowOp t a b).action (xorGate a b * S * (xorGate a b)ᵀ) = S := by
  have tr := congrArg Matrix.transpose (xorGate_sq a b adj)
  rw [transpose_mul, transpose_one] at tr
  rw [rowOp_action,← Matrix.mul_assoc,← Matrix.mul_assoc,xorGate_sq a b adj,
    Matrix.one_mul,Matrix.mul_assoc,tr,Matrix.mul_one]

theorem diag_cancel (a : Fin n) (x : ZMod 2) (S : Square n) :
    single a a x + (single a a x + S) = S := by
  ext i j
  simp only [Matrix.add_apply,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

def inverseBox (t : ℕ) (a b : Fin n) (x : ZMod 2) : StairBox → List (BoxOp n)
  | .plain => [.diag (t+1) a x, rowOp (t+2) a b]
  | .before => [rowOp t b a, .diag (t+1) a x, rowOp (t+2) a b]
  | .after => [rowOp t a b, .diag (t+1) b x, rowOp (t+2) b a]

def correction (a b : Fin n) (x : ZMod 2) : StairBox → Square n
  | .plain | .before => boxCorrection a b x
  | .after => boxCorrection b a x

theorem inverse_box_action (t : ℕ) (a b : Fin n) (adj : lineAdjacent a b)
    (x : ZMod 2) (box : StairBox) (S : Square n) :
    execute BoxOp.action (inverseBox t a b x box)
      (boxX a b box * S * (boxX a b box)ᵀ + correction a b x box) = S := by
  have core (a b : Fin n) (h : lineAdjacent a b) (T : Square n) :
      single a a x + (rowOp (t+2) a b).action
        (xorGate a b * T * (xorGate a b)ᵀ + boxCorrection a b x) = T := by
    rw [boxCorrection_diag, add_comm, ← Matrix.add_mul, ← Matrix.mul_add, rowOp_inv _ _ _ h]
    simpa only [add_left_comm, add_comm] using diag_cancel a x T
  cases box with
  | plain => exact core a b adj S
  | before =>
    change (rowOp t b a).action (single a a x + (rowOp (t+2) a b).action
      ((xorGate a b * xorGate b a) * S * (xorGate a b * xorGate b a)ᵀ +
        boxCorrection a b x)) = _
    have e : (xorGate a b * xorGate b a) * S * (xorGate a b * xorGate b a)ᵀ =
        xorGate a b * (xorGate b a * S * (xorGate b a)ᵀ) * (xorGate a b)ᵀ := by
      simp only [transpose_mul,Matrix.mul_assoc]
    rw [e,core a b adj,rowOp_inv _ _ _ adj.symm]
  | after =>
    change (rowOp t a b).action (single b b x + (rowOp (t+2) b a).action
      ((xorGate b a * xorGate a b) * S * (xorGate b a * xorGate a b)ᵀ +
        boxCorrection b a x)) = _
    have e : (xorGate b a * xorGate a b) * S * (xorGate b a * xorGate a b)ᵀ =
        xorGate b a * (xorGate a b * S * (xorGate a b)ᵀ) * (xorGate b a)ᵀ := by
      simp only [transpose_mul,Matrix.mul_assoc]
    rw [e,core b a adj.symm,rowOp_inv _ _ _ adj]
end LineReduction

/- TimeBuckets -/
namespace LineReduction.StairTiming
variable {α : Type*}

def buckets (time : α → ℕ) (xs : List α) (depth : ℕ) : List (List α) :=
  (List.range depth).map (fun t => xs.filter (fun a => time a = t))

private theorem filter_split (time : α → ℕ) (xs : List α) (d : ℕ)
    (sorted : xs.Pairwise (fun a b => time a ≤ time b))
    (bounded : ∀ a ∈ xs, time a ≤ d) :
    xs.filter (fun a => time a < d) ++ xs.filter (fun a => time a = d) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    have ha := bounded a List.mem_cons_self
    have hx : ∀ b ∈ xs, time b ≤ d := fun b hb => bounded b (List.mem_cons_of_mem _ hb)
    rcases lt_or_eq_of_le ha with h | h
    · simp [h, Nat.ne_of_lt h, ih tail hx]
    · have zero : xs.filter (fun a => time a < d) = [] := List.filter_eq_nil_iff.mpr (by
        intro b hb
        have h' := head b hb
        simp [← h, Nat.not_lt_of_ge h'])
      have all : xs.filter (fun a => time a = d) = xs := List.filter_eq_self.mpr (by
        intro b hb
        have h' := head b hb
        have e := hx b hb
        simp [show time b = d by omega])
      simp [h, zero, all]

theorem flatten_buckets (time : α → ℕ) (xs : List α) (depth : ℕ)
    (sorted : xs.Pairwise (fun a b => time a ≤ time b))
    (bound : ∀ a ∈ xs, time a < depth) :
    (buckets time xs depth).flatten = xs := by
  induction depth generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a xs => exact (Nat.not_lt_zero _ (bound a List.mem_cons_self)).elim
  | succ d ih =>
    let first := xs.filter (fun a => time a < d)
    have filter_same (t : ℕ) (ht : t < d) :
        first.filter (fun a => time a = t) = xs.filter (fun a => time a = t) := by
      simp only [first, List.filter_filter]
      congr 1
      funext a
      by_cases ha : time a = t
      · simp [ha, ht]
      · simp [ha]
    have eq : buckets time first d = buckets time xs d := by
      unfold buckets
      apply List.map_congr_left
      intro t ht
      exact filter_same t (List.mem_range.mp ht)
    have sorted_first : first.Pairwise (fun a b => time a ≤ time b) :=
      sorted.sublist List.filter_sublist
    have bound_first : ∀ a ∈ first, time a < d := fun a ha => by
      simpa using (List.mem_filter.mp ha).2
    rw [buckets, List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    change (buckets time xs d).flatten ++ _ = _
    rw [← eq, ih first sorted_first bound_first]
    exact filter_split time xs d sorted (fun a ha => Nat.le_of_lt_succ (bound a ha))

theorem pairwise_filtered (time : α → ℕ) (xs : List α) (t : ℕ)
    (r : α → α → Prop)
    (h : xs.Pairwise (fun a b => time a = time b → r a b)) :
    (xs.filter (fun a => time a = t)).Pairwise r := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ⟨head,tail⟩ := List.pairwise_cons.mp h
    by_cases ht : time a = t
    · simp only [List.filter_cons, ht, decide_true, ite_true, List.pairwise_cons]
      refine ⟨?_, ih tail⟩
      intro b bm
      have e : time b = t := by simpa using (List.mem_filter.mp bm).2
      exact head b (List.mem_of_mem_filter bm) (ht.trans e.symm)
    · simpa [ht] using ih tail

/-- Boxes put into any common slot have disjoint supports. -/
theorem pairwise_slot {n t : ℕ} (xs : List (ℕ × ℕ))
    (valid : ∀ a ∈ xs, Valid n a.1 a.2) (nodup : xs.Nodup) :
    (xs.filter (fun a => slot n a.1 a.2 = t)).Pairwise
      (fun a b => a.2+1 < b.2 ∨ b.2+1 < a.2) := by
  apply pairwise_filtered (fun a : ℕ × ℕ => slot n a.1 a.2) xs t
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij same
  have ne : xs[i] ≠ xs[j] := by
    intro e
    have nd := (List.nodup_iff_injective_getElem.mp nodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e
    exact ij.ne (congrArg Fin.val nd)
  exact separated_of_same_slot (valid _ (List.getElem_mem hi)) (valid _ (List.getElem_mem hj))
    ne same

end LineReduction.StairTiming

/- LayerPlan -/
open Matrix
namespace LineReduction
variable {n : ℕ}

theorem execute_append {α β : Type*} (f : α → β → β)
    (a b : List α) (x : β) :
    execute f (a ++ b) x = execute f a (execute f b x) := by
  exact List.foldr_append ..

theorem layer_list (ls : List (List (BoxOp n)))
    (dis : ∀ l ∈ ls, l.Pairwise fun a b => lineDisjoint a.support b.support)
    (adj : ∀ l ∈ ls, ∀ g : TimedGate n, BoxOp.gate g ∈ l → lineAdjacent g.wire.1 g.wire.2)
    {d : ℕ} {S : Square n} (r : Ready S d) :
    Ready (execute BoxOp.action ls.flatten S) (ls.length+d) := by
  induction ls with
  | nil => simpa [execute] using r
  | cons l ls ih =>
    rw [List.flatten_cons,execute_append,List.length_cons,show ls.length+1+d=1+(ls.length+d) by omega]
    exact op_bucket_ready l (dis l List.mem_cons_self) (adj l List.mem_cons_self)
      (ih (fun l hl => dis l (List.mem_cons_of_mem _ hl))
        (fun l hl => adj l (List.mem_cons_of_mem _ hl)))

theorem time_buckets (ops : List (BoxOp n)) (depth : ℕ)
    (range : ∀ a ∈ ops, a.time < depth)
    (cross : ops.Pairwise fun a b => b.time < a.time → lineDisjoint a.support b.support)
    (same : ops.Pairwise fun a b => a.time = b.time → lineDisjoint a.support b.support)
    (adj : ∀ g : TimedGate n, BoxOp.gate g ∈ ops → lineAdjacent g.wire.1 g.wire.2) :
    let ls := StairTiming.buckets BoxOp.time
      (ops.insertionSort (fun a b => a.time ≤ b.time)) depth
    (∀ l ∈ ls, l.Pairwise fun a b => lineDisjoint a.support b.support) ∧
    (∀ l ∈ ls, ∀ g : TimedGate n, BoxOp.gate g ∈ l → lineAdjacent g.wire.1 g.wire.2) ∧
    (∀ S, execute BoxOp.action ls.flatten S = execute BoxOp.action ops S) := by
  let le := fun a b : BoxOp n => a.time ≤ b.time
  let sorted := ops.insertionSort le
  let ls := StairTiming.buckets BoxOp.time sorted depth
  have hord : sorted.Pairwise le := by
    let : Std.Total le := ⟨fun a b => le_total a.time b.time⟩
    let : IsTrans _ le := ⟨fun _ _ _ => Nat.le_trans⟩
    exact List.pairwise_insertionSort le _
  have memb {a : BoxOp n} : a ∈ sorted ↔ a ∈ ops := List.mem_insertionSort le
  have hflat : ls.flatten = sorted := StairTiming.flatten_buckets _ _ _ hord
    (fun a ha => range a (memb.mp ha))
  have same' : sorted.Pairwise fun a b => a.time = b.time → lineDisjoint a.support b.support := by
    let : Std.Symm (fun a b : BoxOp n => a.time = b.time → lineDisjoint a.support b.support) :=
      ⟨fun _ _ h eq => disjoint_symm (h eq.symm)⟩
    exact (List.Perm.pairwise_iff (fun {_ _} h he => disjoint_symm (h he.symm)) (List.perm_insertionSort le ops)).mpr same
  have legs : ∀ l ∈ ls, l.Pairwise fun a b => lineDisjoint a.support b.support := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact StairTiming.pairwise_filtered _ _ i _ same'
  have adj' : ∀ l ∈ ls, ∀ g : TimedGate n, BoxOp.gate g ∈ l → lineAdjacent g.wire.1 g.wire.2 := by
    intro l hl g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact adj g (memb.mp (List.mem_of_mem_filter hg))
  exact ⟨legs,adj',fun S => by rw [hflat]; exact reorder_box_ops ops cross S⟩

theorem time_plan (ops : List (BoxOp n)) (depth : ℕ)
    (range : ∀ a ∈ ops, a.time < depth)
    (cross : ops.Pairwise fun a b => b.time < a.time → lineDisjoint a.support b.support)
    (same : ops.Pairwise fun a b => a.time = b.time → lineDisjoint a.support b.support)
    (adj : ∀ g : TimedGate n, BoxOp.gate g ∈ ops → lineAdjacent g.wire.1 g.wire.2)
    {d : ℕ} {S : Square n} (r : Ready S d) :
    Ready (execute BoxOp.action ops S) (depth+d) := by
  obtain ⟨legs,adj',eq⟩ := time_buckets ops depth range cross same adj
  have prep := layer_list _ legs adj' r
  rw [eq, show (StairTiming.buckets BoxOp.time
    (ops.insertionSort (fun a b => a.time ≤ b.time)) depth).length = depth by
      simp [StairTiming.buckets]] at prep
  exact prep
end LineReduction

/- FreeClock -/
open Matrix
namespace LineReduction
variable {n : ℕ}

theorem diag_bucket_ready (ops : List (BoxOp n)) (empty : gateOps ops = [])
    (dis : ops.Pairwise fun a b => lineDisjoint a.support b.support)
    {S : Square n} {d : ℕ} (h : Ready S d) :
    Ready (execute BoxOp.action ops S) d := by
  rw [execute_ops ops dis,empty]
  exact add_diagonal h (ops_symm ops) (ops_diagonal ops)

theorem clock_layers (ls : List (ℕ × List (BoxOp n)))
    (dis : ∀ l ∈ ls, l.2.Pairwise fun a b => lineDisjoint a.support b.support)
    (adj : ∀ l ∈ ls, ∀ g : TimedGate n, BoxOp.gate g ∈ l.2 → lineAdjacent g.wire.1 g.wire.2)
    (free : ∀ l ∈ ls, l.1 % 3 = 1 → gateOps l.2 = [])
    {S : Square n} {d : ℕ} (r : Ready S d) :
    Ready (execute BoxOp.action (ls.map Prod.snd).flatten S)
      ((ls.filter (fun l => l.1 % 3 ≠ 1)).length+d) := by
  induction ls with
  | nil => simpa [execute] using r
  | cons l ls ih =>
    have tail := ih (fun q hq => dis q (by simp [hq])) (fun q hq => adj q (by simp [hq]))
      (fun q hq => free q (by simp [hq]))
    simp only [List.map_cons, List.flatten_cons,execute_append]
    by_cases h : l.1 % 3 = 1
    · simpa [h] using diag_bucket_ready l.2 (free l (by simp) h) (dis l (by simp)) tail
    · simpa [h, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using
        op_bucket_ready l.2 (dis l (by simp)) (adj l (by simp)) tail

theorem charged_count (k : ℕ) :
    ((List.range (3*k)).filter (fun t => !decide (t % 3 = 1))).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : 3*(k+1) = 3*k+1+1+1 := by omega
    have e₀ : (3*k) % 3 ≠ 1 := by omega
    have e₁ : (3*k+1) % 3 = 1 := by omega
    have e₂ : (3*k+1+1) % 3 ≠ 1 := by omega
    rw [eq, List.range_succ, List.range_succ, List.range_succ]
    simp [e₁]
    rw [ih]
    omega

theorem gateOps_empty (ops : List (BoxOp n))
    (h : ∀ g : TimedGate n, BoxOp.gate g ∉ ops) :
    gateOps ops = [] := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    cases a with
    | gate g => exact (h g List.mem_cons_self).elim
    | diag => exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem free_clock (ops : List (BoxOp n)) (k : ℕ)
    (range : ∀ a ∈ ops, a.time < 3*k)
    (cross : ops.Pairwise fun a b => b.time < a.time → lineDisjoint a.support b.support)
    (same : ops.Pairwise fun a b => a.time = b.time → lineDisjoint a.support b.support)
    (adj : ∀ g : TimedGate n, BoxOp.gate g ∈ ops → lineAdjacent g.wire.1 g.wire.2)
    (gate_time : ∀ g : TimedGate n, BoxOp.gate g ∈ ops → g.slot % 3 ≠ 1)
    {d : ℕ} {S : Square n} (r : Ready S d) :
    Ready (execute BoxOp.action ops S) (2*k+d) := by
  let le := fun a b : BoxOp n => a.time ≤ b.time
  let sorted := ops.insertionSort le
  let block := fun t => sorted.filter (fun a => a.time = t)
  let ls := (List.range (3*k)).map (fun t => (t,block t))
  obtain ⟨dis,adjs,eq⟩ := time_buckets ops (3*k) range cross same adj
  have map_eq : ls.map Prod.snd = StairTiming.buckets BoxOp.time sorted (3*k) := by
    simp [ls,block,StairTiming.buckets,List.map_map,Function.comp_def]
  have prep := clock_layers ls (fun l hl => dis l.2 (by rw [← map_eq]; exact List.mem_map.mpr ⟨l,hl,rfl⟩))
    (fun l hl => adjs l.2 (by rw [← map_eq]; exact List.mem_map.mpr ⟨l,hl,rfl⟩)) ?_ r
  · rw [map_eq,eq] at prep
    simpa [ls,List.filter_map,Function.comp_def,charged_count] using prep
  · intro l hl h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
    apply gateOps_empty
    intro g hg
    obtain ⟨m,e⟩ := List.mem_filter.mp hg
    have ht : g.slot = t := by exact of_decide_eq_true e
    exact gate_time g ((List.mem_insertionSort le).mp m) (ht ▸ h)
end LineReduction

/- BoxPlan -/
namespace LineReduction
variable {n : ℕ}

structure PlannedBox (n : ℕ) where
  time : ℕ
  a : Fin n
  b : Fin n
  bit : ZMod 2
  kind : StairBox

def PlannedBox.ops (u : PlannedBox n) :=
  inverseBox (3*u.time) u.a u.b u.bit u.kind

theorem PlannedBox.supports (u : PlannedBox n) (i : BoxOp n) (hi : i ∈ u.ops) :
    (i.support.1 = u.a ∨ i.support.1 = u.b) ∧ (i.support.2 = u.a ∨ i.support.2 = u.b) ∧
      3*u.time ≤ i.time ∧ i.time < 3*u.time+3 := by
  cases hk : u.kind <;>
    simp only [PlannedBox.ops,hk,inverseBox,List.mem_cons,List.not_mem_nil,or_false] at hi <;>
    rcases hi with rfl | rfl | rfl <;> simp [rowOp,BoxOp.support,BoxOp.time]

theorem PlannedBox.ordered (u : PlannedBox n) :
    u.ops.Pairwise (fun a b => a.time < b.time) := by
  cases hk : u.kind <;> simp [PlannedBox.ops,hk,inverseBox,rowOp,BoxOp.time]

theorem PlannedBox.gates (u : PlannedBox n) (h : lineAdjacent u.a u.b)
    (g : TimedGate n) (hg : BoxOp.gate g ∈ u.ops) :
    lineAdjacent g.wire.1 g.wire.2 ∧ g.slot % 3 ≠ 1 := by
  cases hk : u.kind <;> simp [PlannedBox.ops,hk,inverseBox,rowOp] at hg
  · subst g
    exact ⟨h.symm,by dsimp; omega⟩
  · rcases hg with rfl | rfl
    · exact ⟨h,by dsimp; omega⟩
    · exact ⟨h.symm,by dsimp; omega⟩
  · rcases hg with rfl | rfl
    · exact ⟨h.symm,by dsimp; omega⟩
    · exact ⟨h,by dsimp; omega⟩

theorem planned_parallel (bs : List (PlannedBox n)) (k : ℕ)
    (time : ∀ b ∈ bs, b.time < k)
    (adj : ∀ b ∈ bs, lineAdjacent b.a b.b)
    (order : bs.Pairwise fun a b =>
      b.time ≤ a.time → lineDisjoint (a.a,a.b) (b.a,b.b))
    {S : Square n} {d : ℕ} (r : Ready S d) :
    Ready (execute BoxOp.action (bs.flatMap PlannedBox.ops) S) (2*k+d) := by
  have pair : (bs.flatMap PlannedBox.ops).Pairwise
      (fun a b => b.time ≤ a.time → lineDisjoint a.support b.support) := by
    rw [List.pairwise_flatMap]
    refine ⟨?_,?_⟩
    · intro u _
      exact u.ordered.imp fun {_ _} lt le => (Nat.not_le_of_lt lt le).elim
    · refine order.imp fun {u v} h i hi j hj tij => ?_
      obtain ⟨i₁,i₂,tsi,tei⟩ := u.supports i hi
      obtain ⟨j₁,j₂,tsj,tej⟩ := v.supports j hj
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h (by omega)
      refine ⟨?_,?_ ,?_ ,?_⟩ <;>
        first
        | rcases i₁ with eq | eq <;> rcases j₁ with eq' | eq' <;> rw [eq,eq'] <;> assumption
        | rcases i₁ with eq | eq <;> rcases j₂ with eq' | eq' <;> rw [eq,eq'] <;> assumption
        | rcases i₂ with eq | eq <;> rcases j₁ with eq' | eq' <;> rw [eq,eq'] <;> assumption
        | rcases i₂ with eq | eq <;> rcases j₂ with eq' | eq' <;> rw [eq,eq'] <;> assumption
  have gates (g : TimedGate n) (hg : BoxOp.gate g ∈ bs.flatMap PlannedBox.ops) :=
    let ⟨b,hb,hm⟩ := List.mem_flatMap.mp hg
    b.gates (adj b hb) g hm
  refine free_clock _ k ?_ (pair.imp fun {_ _} h lt => h lt.le)
    (pair.imp fun {_ _} h e => h (by rw [e])) (fun g hg => (gates g hg).1)
    (fun g hg => (gates g hg).2) r
  intro i hi
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hi
  have x := time b hb
  have y := (b.supports i hm).2.2.2
  omega
end LineReduction

/- FourClock -/
open Matrix
namespace LineReduction
variable {n : ℕ}

private theorem parity_layers (ls : List (ℕ × List (BoxOp n)))
    (dis : ∀ l ∈ ls, l.2.Pairwise fun a b => lineDisjoint a.support b.support)
    (adj : ∀ l ∈ ls, ∀ g : TimedGate n, BoxOp.gate g ∈ l.2 → lineAdjacent g.wire.1 g.wire.2)
    (free : ∀ l ∈ ls, l.1 % 2 ≠ 1 → gateOps l.2 = [])
    {S : Square n} {d : ℕ} (r : Ready S d) :
    Ready (execute BoxOp.action (ls.map Prod.snd).flatten S)
      ((ls.filter (fun l => l.1 % 2 = 1)).length + d) := by
  induction ls with
  | nil => simpa [execute] using r
  | cons l ls ih =>
    have tail := ih (fun q hq => dis q (by simp [hq])) (fun q hq => adj q (by simp [hq]))
      (fun q hq => free q (by simp [hq]))
    simp only [List.map_cons, List.flatten_cons, execute_append]
    by_cases paid : l.1 % 2 = 1
    · simpa [paid, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using
        op_bucket_ready l.2 (dis l (by simp)) (adj l (by simp)) tail
    · simpa [paid] using diag_bucket_ready l.2 (free l (by simp) paid) (dis l (by simp)) tail

private theorem odd_slots (k : ℕ) :
    ((List.range (2*k)).filter (fun t => t % 2 = 1)).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2*(k+1) = 2*k+1+1 := by omega
    rw [e, List.range_succ, List.range_succ]
    simp [ih]

theorem four_clock (ops : List (BoxOp n)) (k : ℕ)
    (range : ∀ a ∈ ops, a.time < 4*k)
    (cross : ops.Pairwise fun a b => b.time < a.time → lineDisjoint a.support b.support)
    (same : ops.Pairwise fun a b => a.time = b.time → lineDisjoint a.support b.support)
    (adj : ∀ g : TimedGate n, BoxOp.gate g ∈ ops → lineAdjacent g.wire.1 g.wire.2)
    (gate_time : ∀ g : TimedGate n, BoxOp.gate g ∈ ops → g.slot % 2 = 1)
    {d : ℕ} {S : Square n} (r : Ready S d) :
    Ready (execute BoxOp.action ops S) (2*k+d) := by
  let le := fun a b : BoxOp n => a.time ≤ b.time
  let sorted := ops.insertionSort le
  let block := fun t => sorted.filter (fun a => a.time = t)
  let ls := (List.range (4*k)).map (fun t => (t,block t))
  obtain ⟨dis,adjs,eq⟩ := time_buckets ops (4*k) range cross same adj
  have map_eq : ls.map Prod.snd = StairTiming.buckets BoxOp.time sorted (4*k) := by
    simp [ls,block,StairTiming.buckets,List.map_map,Function.comp_def]
  have prep := parity_layers ls (fun l hl => dis l.2 (by rw [← map_eq]; exact List.mem_map.mpr ⟨l,hl,rfl⟩))
    (fun l hl => adjs l.2 (by rw [← map_eq]; exact List.mem_map.mpr ⟨l,hl,rfl⟩)) ?_ r
  · rw [map_eq,eq] at prep
    have count : ((List.range (4*k)).filter (fun t => t % 2 = 1)).length = 2*k := by
      simpa only [← Nat.mul_assoc] using odd_slots (2*k)
    simpa [ls,List.filter_map,Function.comp_def,count] using prep
  · intro l hl h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
    apply gateOps_empty
    intro g hg
    obtain ⟨mem,e⟩ := List.mem_filter.mp hg
    have ht : g.slot = t := of_decide_eq_true e
    exact h (ht ▸ gate_time g ((List.mem_insertionSort le).mp mem))
end LineReduction

/- FourBox -/
open Matrix
namespace LineReduction
variable {n : ℕ}

/-- Give an operation a new time while preserving its support and action. -/
def BoxOp.retime (f : ℕ → ℕ) : BoxOp n → BoxOp n
  | .gate g => .gate { g with slot := f g.slot }
  | .diag t i x => .diag (f t) i x

@[simp] theorem BoxOp.time_retime (f : ℕ → ℕ) (a : BoxOp n) :
    (a.retime f).time = f a.time := by cases a <;> rfl

@[simp] theorem BoxOp.support_retime (f : ℕ → ℕ) (a : BoxOp n) :
    (a.retime f).support = a.support := by cases a <;> rfl

@[simp] theorem BoxOp.action_retime (f : ℕ → ℕ) (a : BoxOp n) :
    (a.retime f).action = a.action := by cases a <;> rfl

theorem execute_retime (f : ℕ → ℕ) (ops : List (BoxOp n)) (S : Square n) :
    execute BoxOp.action (ops.map (BoxOp.retime f)) S = execute BoxOp.action ops S := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    change (a.retime f).action (execute BoxOp.action (ops.map (BoxOp.retime f)) S) =
      a.action (execute BoxOp.action ops S)
    rw [BoxOp.action_retime, ih]

/-- A box slot reserves its first micro-slot for extra free phases.
The two XORs occupy the odd micro-slots. -/
def inverseBox4 (t : ℕ) (a b : Fin n) (x : ZMod 2) (box : StairBox) : List (BoxOp n) :=
  inverseBox (4*t+1) a b x box

theorem inverseBox_action_time (s t : ℕ) (a b : Fin n) (x : ZMod 2) (box : StairBox)
    (S : Square n) :
    execute BoxOp.action (inverseBox s a b x box) S =
      execute BoxOp.action (inverseBox t a b x box) S := by
  cases box <;> rfl

theorem inverseBox4_action (s t : ℕ) (a b : Fin n) (x : ZMod 2) (box : StairBox)
    (S : Square n) :
    execute BoxOp.action (inverseBox4 t a b x box) S =
      execute BoxOp.action (inverseBox s a b x box) S :=
  inverseBox_action_time _ _ _ _ _ _ _

theorem inverseBox4_gates (t : ℕ) (a b : Fin n) (x : ZMod 2) (box : StairBox)
    (g : TimedGate n) (hg : BoxOp.gate g ∈ inverseBox4 t a b x box) :
    (g.slot = 4*t+1 ∨ g.slot = 4*t+3) ∧ (g.wire = (a,b) ∨ g.wire = (b,a)) := by
  cases box <;>
    simp [inverseBox4, inverseBox, rowOp] at hg ⊢
  · subst g
    exact ⟨Or.inr rfl, Or.inr rfl⟩
  · rcases hg with rfl | rfl
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩
  · rcases hg with rfl | rfl
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩

theorem inverseBox4_diags (t : ℕ) (a b : Fin n) (x : ZMod 2) (box : StairBox)
    (micro : ℕ) (i : Fin n) (v : ZMod 2)
    (hi : BoxOp.diag micro i v ∈ inverseBox4 t a b x box) :
    micro = 4*t+2 ∧ (i = a ∨ i = b) ∧ v = x := by
  cases box <;>
    simp [inverseBox4, inverseBox, rowOp] at hi
  · exact ⟨hi.1.trans (by omega), Or.inl hi.2.1, hi.2.2⟩
  · exact ⟨hi.1.trans (by omega), Or.inl hi.2.1, hi.2.2⟩
  · exact ⟨hi.1.trans (by omega), Or.inr hi.2.1, hi.2.2⟩

theorem inverseBox4_supports (t : ℕ) (a b : Fin n) (x : ZMod 2) (box : StairBox)
    (i : BoxOp n) (hi : i ∈ inverseBox4 t a b x box) :
    (i.support.1 = a ∨ i.support.1 = b) ∧ (i.support.2 = a ∨ i.support.2 = b) ∧
      4*t+1 ≤ i.time ∧ i.time < 4*t+4 := by
  cases i with
  | gate g =>
    obtain ⟨ts,w⟩ := inverseBox4_gates t a b x box g hi
    change (g.wire.1 = a ∨ g.wire.1 = b) ∧ (g.wire.2 = a ∨ g.wire.2 = b) ∧
      4*t+1 ≤ g.slot ∧ g.slot < 4*t+4
    rcases w with w | w <;> rw [w] <;> simp <;> omega
  | diag s i v =>
    obtain ⟨ts,w,_⟩ := inverseBox4_diags t a b x box s i v hi
    exact ⟨w,w,by change 4*t+1 ≤ s; omega,by change s < 4*t+4; omega⟩

theorem inverseBox4_ordered (t : ℕ) (a b : Fin n) (x : ZMod 2) (box : StairBox) :
    (inverseBox4 t a b x box).Pairwise (fun i j => i.time < j.time) := by
  cases box <;> simp [inverseBox4,inverseBox,rowOp,BoxOp.time]

def PlannedBox.ops4 (u : PlannedBox n) : List (BoxOp n) :=
  inverseBox4 u.time u.a u.b u.bit u.kind

theorem PlannedBox.action_ops4 (u : PlannedBox n) (S : Square n) :
    execute BoxOp.action u.ops4 S = execute BoxOp.action u.ops S :=
  inverseBox4_action _ _ _ _ _ _ _

theorem execute_flatMap_ops4 (bs : List (PlannedBox n)) (S : Square n) :
    execute BoxOp.action (bs.flatMap PlannedBox.ops4) S =
      execute BoxOp.action (bs.flatMap PlannedBox.ops) S := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,execute_append,execute_append,ih,a.action_ops4]
end LineReduction

/- GlobalChunks -/
namespace LineReduction.GlobalTiming
open Matrix

/-- A box together with its certified four-micro-slot implementation. -/
structure Chunk (l r : ℕ) where
  label : Box
  ops : List (BoxOp (l+r))
  valid : label.Valid l r
  supports : ∀ a ∈ ops, OnEdge a.support (label.edge.index l)
  times : ∀ a ∈ ops, 4*label.clock l r ≤ a.time ∧ a.time < 4*label.clock l r+4
  order : ops.Pairwise fun a b => b.time ≤ a.time → lineDisjoint a.support b.support
  adj : ∀ g : TimedGate (l+r), BoxOp.gate g ∈ ops → lineAdjacent g.wire.1 g.wire.2
  parity : ∀ g : TimedGate (l+r), BoxOp.gate g ∈ ops → g.slot % 2 = 1

variable {l r : ℕ}

theorem chunks_between (a b : Chunk l r) (ab : b.label.Before a.label)
    (p : BoxOp (l+r)) (hp : p ∈ a.ops) (q : BoxOp (l+r)) (hq : q ∈ b.ops)
    (inv : q.time ≤ p.time) : lineDisjoint p.support q.support := by
  obtain ⟨al,au⟩ := a.times p hp
  obtain ⟨bl,bu⟩ := b.times q hq
  have ae : 4*a.label.clock l r + (p.time - 4*a.label.clock l r) = p.time := by omega
  have be : 4*b.label.clock l r + (q.time - 4*b.label.clock l r) = q.time := by omega
  exact micro_disjoint a.valid b.valid ab p.support q.support (a.supports p hp) (b.supports q hq)
    (aSlot:=p.time - 4*a.label.clock l r) (bSlot:=q.time - 4*b.label.clock l r)
    (by omega) (by omega) (by omega)

theorem compile_chunks (cs : List (Chunk l r))
    (order : cs.Pairwise fun a b => b.label.Before a.label)
    {S : Square (l+r)} {d : ℕ} (ready : Ready S d) :
    Ready (execute BoxOp.action (cs.flatMap Chunk.ops) S) (2*(max l r+1)+d) := by
  let ops := cs.flatMap Chunk.ops
  have hpair : ops.Pairwise fun p q => q.time ≤ p.time → lineDisjoint p.support q.support := by
    dsimp only [ops]
    rw [List.pairwise_flatMap]
    exact ⟨fun c _ => c.order, order.imp fun {a b} ab => chunks_between a b ab⟩
  refine four_clock ops (max l r+1) ?_ (hpair.imp fun {_ _} h lt => h lt.le)
    (hpair.imp fun {_ _} h eq => h eq.symm.le) ?_ ?_ ready
  · intro p hp
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hp
    have q := (c.times p hc).2
    have b := c.label.clock_le l r
    omega
  · intro g hg
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hg
    exact c.adj g hc
  · intro g hg
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hg
    exact c.parity g hc

/-- A plain or corrected inverse box occupies a chunk whose endpoints are
the wires at the prescribed edge. -/
def stairChunkDir (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r))
    (dir : (a.val = label.edge.index l ∧ b.val = label.edge.index l+1) ∨
      (b.val = label.edge.index l ∧ a.val = label.edge.index l+1)) (x : ZMod 2) (box : StairBox) : Chunk l r where
  label := label
  ops := inverseBox4 (label.clock l r) a b x box
  valid := valid
  supports := by
    intro p hp
    obtain ⟨f,s,_,_⟩ := inverseBox4_supports _ _ _ _ _ _ hp
    rcases dir with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;>
      rcases f with e | e <;> rcases s with e' | e' <;> simp [OnEdge,e,e',ha,hb]
  times := by
    intro p hp
    obtain ⟨_,_,lo,hi⟩ := inverseBox4_supports _ _ _ _ _ _ hp
    exact ⟨by omega,hi⟩
  order := by
    refine (inverseBox4_ordered _ _ _ _ _).imp ?_
    intro i j less bad
    omega
  adj := by
    intro g hg
    obtain ⟨_,edge⟩ := inverseBox4_gates _ _ _ _ _ _ hg
    change g.wire.1.val + 1 = g.wire.2.val ∨ g.wire.2.val + 1 = g.wire.1.val
    rcases dir with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;> rcases edge with e | e <;> simp [e,ha,hb]
  parity := by
    intro g hg
    obtain ⟨time,_⟩ := inverseBox4_gates _ _ _ _ _ _ hg
    rcases time with e | e <;> omega

def stairChunk (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r)) (ha : a.val = label.edge.index l)
    (hb : b.val = label.edge.index l+1) (x : ZMod 2) (box : StairBox) : Chunk l r :=
  stairChunkDir label valid a b (Or.inl ⟨ha,hb⟩) x box

@[simp] theorem stairChunkDir_label (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r))
    (dir : (a.val = label.edge.index l ∧ b.val = label.edge.index l+1) ∨
      (b.val = label.edge.index l ∧ a.val = label.edge.index l+1))
    (x : ZMod 2) (box : StairBox) :
    (stairChunkDir label valid a b dir x box).label = label := rfl

@[simp] theorem stairChunkDir_ops (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r))
    (dir : (a.val = label.edge.index l ∧ b.val = label.edge.index l+1) ∨
      (b.val = label.edge.index l ∧ a.val = label.edge.index l+1))
    (x : ZMod 2) (box : StairBox) :
    (stairChunkDir label valid a b dir x box).ops = inverseBox4 (label.clock l r) a b x box := rfl

/-- A center box has two extra phases in its after-box micro-slot.
The phases have disjoint one-wire supports. -/
def centerChunk (k : ℕ) (valid : (Box.joining k .center).Valid l r)
    (a b : Fin (l+r)) (ha : a.val = l-1) (hb : b.val = l-1+1)
    (bitL bitR : ZMod 2) : Chunk l r :=
  let base := stairChunk (Box.joining k .center) valid a b ha hb 0 .before
  let t := 4*base.label.clock l r
  let extra : List (BoxOp (l+r)) := [.diag t a bitL,.diag t b bitR]
  { label := base.label
    ops := extra ++ base.ops
    valid := base.valid
    supports := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨Or.inl ha,Or.inl ha⟩
        · exact ⟨Or.inr hb,Or.inr hb⟩
      · exact base.supports p hp
    times := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl <;> change t ≤ t ∧ t < t+4 <;> omega
      · exact base.times p hp
    order := by
      rw [List.pairwise_append]
      refine ⟨?_,base.order,?_⟩
      · have hne : a ≠ b := by omega
        simp [extra,BoxOp.support,lineDisjoint,hne]
      · intro p hp q hq bad
        change q ∈ inverseBox4 (base.label.clock l r) a b 0 .before at hq
        have lo := (inverseBox4_supports _ _ _ _ _ _ hq).2.2.1
        simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl
        · change q.time ≤ t at bad
          exact (by omega : False).elim
        · change q.time ≤ t at bad
          exact (by omega : False).elim
    adj := by
      intro g hg
      exact base.adj g (by simpa [extra] using hg)
    parity := by
      intro g hg
      exact base.parity g (by simpa [extra] using hg) }

/-- One CZ at the last micro-slot of a box. -/
def czChunkDir (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r))
    (dir : (a.val = label.edge.index l ∧ b.val = label.edge.index l+1) ∨
      (b.val = label.edge.index l ∧ a.val = label.edge.index l+1)) : Chunk l r where
  label := label
  ops := [BoxOp.gate ⟨4*label.clock l r+3,(a,b),false⟩]
  valid := valid
  supports := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rcases dir with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact ⟨Or.inl ha,Or.inr hb⟩
    · exact ⟨Or.inr ha,Or.inl hb⟩
  times := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    simp [BoxOp.time]
  order := by simp
  adj := by
    intro g hg
    have e := List.mem_singleton.mp hg
    cases e
    rcases dir with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact Or.inl (ha ▸ hb.symm)
    · exact Or.inr (hb ▸ ha.symm)
  parity := by
    intro g hg
    have e := List.mem_singleton.mp hg
    cases e
    change (4*label.clock l r+3)%2 = 1
    omega

def czChunk (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r)) (ha : a.val = label.edge.index l)
    (hb : b.val = label.edge.index l+1) : Chunk l r :=
  czChunkDir label valid a b (Or.inl ⟨ha,hb⟩)

@[simp] theorem czChunkDir_label (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r))
    (dir : (a.val = label.edge.index l ∧ b.val = label.edge.index l+1) ∨
      (b.val = label.edge.index l ∧ a.val = label.edge.index l+1)) :
    (czChunkDir label valid a b dir).label = label := rfl

@[simp] theorem czChunkDir_ops (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r))
    (dir : (a.val = label.edge.index l ∧ b.val = label.edge.index l+1) ∨
      (b.val = label.edge.index l ∧ a.val = label.edge.index l+1)) :
    (czChunkDir label valid a b dir).ops =
      [BoxOp.gate ⟨4*label.clock l r+3,(a,b),false⟩] := rfl

@[simp] theorem stairChunk_label (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r)) (ha : a.val = label.edge.index l)
    (hb : b.val = label.edge.index l+1) (x : ZMod 2) (box : StairBox) :
    (stairChunk label valid a b ha hb x box).label = label := rfl

@[simp] theorem stairChunk_ops (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r)) (ha : a.val = label.edge.index l)
    (hb : b.val = label.edge.index l+1) (x : ZMod 2) (box : StairBox) :
    (stairChunk label valid a b ha hb x box).ops = inverseBox4 (label.clock l r) a b x box := rfl

@[simp] theorem centerChunk_label (k : ℕ) (valid : (Box.joining k .center).Valid l r)
    (a b : Fin (l+r)) (ha : a.val = l-1) (hb : b.val = l-1+1) (bitL bitR : ZMod 2) :
    (centerChunk k valid a b ha hb bitL bitR).label = .joining k .center := rfl

@[simp] theorem centerChunk_ops (k : ℕ) (valid : (Box.joining k .center).Valid l r)
    (a b : Fin (l+r)) (ha : a.val = l-1) (hb : b.val = l-1+1) (bitL bitR : ZMod 2) :
    (centerChunk k valid a b ha hb bitL bitR).ops =
      [BoxOp.diag (4*(Box.joining k .center).clock l r) a bitL,
       BoxOp.diag (4*(Box.joining k .center).clock l r) b bitR] ++
      inverseBox4 ((Box.joining k .center).clock l r) a b 0 .before := rfl

@[simp] theorem czChunk_label (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r)) (ha : a.val = label.edge.index l) (hb : b.val = label.edge.index l+1) :
    (czChunk label valid a b ha hb).label = label := rfl

@[simp] theorem czChunk_ops (label : Box) (valid : label.Valid l r)
    (a b : Fin (l+r)) (ha : a.val = label.edge.index l) (hb : b.val = label.edge.index l+1) :
    (czChunk label valid a b ha hb).ops =
      [BoxOp.gate ⟨4*label.clock l r+3,(a,b),false⟩] := rfl

end LineReduction.GlobalTiming

/- StairPair -/
open Matrix
namespace LineReduction
variable {n : ℕ}

/-- The wire beyond the acting prefix is a spectator. -/
theorem StairPath.spectator {k : ℕ} {A : Square n} (path : StairPath n k A)
    (i : Fin n) (hi : k < i.val) (v : Fin n → ZMod 2) : (A *ᵥ v) i = v i := by
  induction path with
  | start => simp
  | step _ a b lo eq box ih =>
    rw [← mulVec_mulVec, box_other a b _ _ (by omega) (by omega), ih (by omega)]

theorem StairPath.spectator_col {k : ℕ} {A : Square n} (path : StairPath n k A)
    (i : Fin n) (hi : k < i.val) (S : Square n) (j : Fin n) :
    (A * S * Aᵀ) j i = (A *ᵥ fun r => S r i) j := by
  have e := path.spectator i hi (fun r => (A * S) j r)
  rw [Matrix.mul_apply]
  simp only [transpose_apply, mul_comm ((A * S) j _)]
  exact e

/-- The staircase eliminates the two exposed endpoints up to a
single mutual edge. This form retains the path for depth pipelining. -/
theorem two_endpoints (S : Square n) (sym : Sᵀ = S) (k : ℕ) (b : Fin n)
    (hb : b.val = k + 1) :
    ∃ (A T : Square n) (cost : ℕ), StairPath n k A ∧ cost ≤ 2*k ∧ Tᵀ = T ∧
      (∀ a i : Fin n, a.val = k → i.val < k → T a i = 0 ∧ T b i = 0) ∧
      (∀ t, Schedule T t → Schedule S (t+cost)) := by
  obtain ⟨A,path,h⟩ := staircase_prefix (fun i => S i b) k (by omega)
  obtain ⟨T,c,hc,ht,hz,hu,back⟩ := path.isolate S sym
  refine ⟨A,T,c,path,hc,ht,?_,back⟩
  intro a i ha hi
  refine ⟨hz a i ha hi, ?_⟩
  have e : (A * S * Aᵀ)ᵀ = A * S * Aᵀ := by
    simp [transpose_mul, sym, Matrix.mul_assoc]
  rw [hu b i (by omega), ← transpose_apply (A * S * Aᵀ) i b, e, path.spectator_col b (by omega)]
  exact h i hi

theorem remove_pair (T : Square n) (sym : Tᵀ = T) (a b : Fin n)
    (adj : lineAdjacent a b) :
    ∃ D : Square n, Dᵀ = D ∧ D a b = 0 ∧
      (∀ i j : Fin n, i ≠ a → i ≠ b → D i j = T i j) ∧
      (∀ t, Schedule D t → Schedule T (t+1)) := by
  have ne : a ≠ b := by
    unfold lineAdjacent at adj
    intro e
    subst b
    omega
  by_cases hz : T a b = 0
  · refine ⟨T, sym, hz, by simp, ?_⟩
    intro t h
    simpa [edges] using h.phase [] (by simp [Legal])
  have bit : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  refine ⟨edge a b + T, ?_, ?_, ?_, ?_⟩
  · simp [edge, transpose_single, sym, add_comm]
  · simp [edge, ne.symm, bit _ hz, CharTwo.add_self_eq_zero]
  · intro i j ia ib
    simp [edge, ia.symm, ib.symm]
  · intro t h
    have hl : Legal [(a,b)] := ⟨fun p hp => by
      obtain rfl := List.mem_singleton.mp hp
      exact adj, by simp⟩
    have h' := h.phase _ hl
    have cancel : edge a b + edge a b = 0 := by
      ext i j
      exact CharTwo.add_self_eq_zero (edge a b i j)
    simpa [edges, ← add_assoc, cancel] using h'

/-- Sequential cost of one entire two-wire elimination.
The remainder has no off-diagonal entry touching the last two wires. -/
theorem staircase_elimination (S : Square n) (sym : Sᵀ = S) (hn : 2 ≤ n) :
    ∃ (D : Square n) (cost : ℕ), cost ≤ 2*(n-2)+1 ∧ Dᵀ = D ∧
      (∀ i j : Fin n, n-2 ≤ i.val → i ≠ j → D i j = 0) ∧
      ∀ t, Schedule D t → Schedule S (t+cost) := by
  let a : Fin n := ⟨n-2, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have av : a.val = n-2 := rfl
  have bv : b.val = n-2+1 := by change n-1 = n-2+1; omega
  obtain ⟨_,T,c,_,hc,ht,hz,back⟩ := two_endpoints S sym _ b bv
  obtain ⟨D,hd,dab,keep,undo⟩ := remove_pair T ht a b (Or.inl (by omega))
  have flip (i j : Fin n) : D i j = D j i := by rw [← transpose_apply D j i, hd]
  refine ⟨D,1+c,by omega,hd,?_,?_⟩
  · intro i j hi ne
    by_cases ja : j = a
    · have e : i = b := by omega
      rw [e, ja, flip, dab]
    by_cases jb : j = b
    · have e : i = a := by omega
      rw [e, jb, dab]
    have hj : j.val < n-2 := by omega
    rw [flip, keep j i ja jb, ← transpose_apply T i j, ht]
    rcases show i = a ∨ i = b by omega with e | e
    · rw [e]; exact (hz a j av hj).1
    · rw [e]; exact (hz a j av hj).2
  · intro t h
    rw [← Nat.add_assoc]
    exact back _ (undo t h)
end LineReduction

/- StairTrace -/
open Matrix
namespace LineReduction
variable {n : ℕ}
theorem StairPath.phase_word {k : ℕ} {A : Square n} (path : StairPath n k A)
    (v : Fin n → ZMod 2) (clock : ℕ → ℕ) :
    ∃ (E : Square n) (bs : List (PlannedBox n)),
      bs.length = k ∧
      (∀ (j : Nat) (h : j < bs.length), (bs[j]).a.val = j ∧
        (bs[j]).b.val = j+1 ∧ (bs[j]).time = clock j) ∧
      (∀ S : Square n, execute BoxOp.action (bs.flatMap PlannedBox.ops) (A * S * Aᵀ + E) = S) ∧
      Eᵀ = E ∧
      (∀ i j : Fin n, k < i.val → E i j = 0) ∧
      ∀ a i : Fin n, a.val = k → i.val < k → E a i = v i := by
  induction path with
  | start =>
    refine ⟨0,[],rfl,by simp,by simp [execute],by simp,by simp,by simp⟩
  | @step k A path a b lo hi box ih =>
    obtain ⟨E,bs,len,loc,back,sym,out,control⟩ := ih
    let B := boxX a b box
    let U := B * E * Bᵀ
    let x := v a - U b a
    let p : PlannedBox n := ⟨clock k, a, b, x, box⟩
    have adj : lineAdjacent a b := Or.inl (by omega)
    have corr : correction a b x box = boxCorrection a b x := by
      cases box <;> first | rfl | exact boxCorrection_symm b a x
    refine ⟨U + boxCorrection a b x,bs++[p],by simp [len],?_,?_,?_,?_,?_⟩
    · intro j hj
      by_cases h : j < bs.length
      · rw [List.getElem_append_left h]
        exact loc j h
      · have eq : j = bs.length := by simp at hj; omega
        subst j
        simp [len,p,lo,hi]
    · intro S
      have e : (B * A) * S * (B * A)ᵀ + (U + boxCorrection a b x) =
          B * (A * S * Aᵀ + E) * Bᵀ + correction a b x box := by
        rw [corr]
        simp [U,transpose_mul,Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul,add_assoc]
      rw [e,List.flatMap_append,execute_append]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      change execute BoxOp.action (bs.flatMap PlannedBox.ops)
        (execute BoxOp.action (inverseBox (3*clock k) a b x box) _) = S
      rw [inverse_box_action _ _ _ adj,back]
    · simp [U, transpose_mul, sym, boxCorrection_transpose, Matrix.mul_assoc]
    · intro i j hi'
      have ia : i ≠ a := by omega
      have ib : i ≠ b := by omega
      have z : (B * E) i = 0 := by
        funext r
        exact (box_frozen a b E i ia ib r box).trans (out i r (by omega))
      have zu : U i j = 0 := by
        unfold U
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro r _
        rw [show (B * E) i r = 0 from congrFun z r, zero_mul]
      simp [zu, boxCorrection, ia.symm, ib.symm]
    · intro r i er ei
      have rb : r = b := by omega
      subst r
      by_cases e : i = a
      · subst i
        have ne : a ≠ b := by omega
        simp [boxCorrection, ne, ne.symm, x]
      have ib : i ≠ b := by omega
      have ze : ∀ j, E b j = 0 := fun j => out b j (by omega)
      have u : U b i = v i := by
        unfold U B
        rw [box_fixed_col _ _ _ _ e ib, box_row _ _ (by omega) E ze, control a i lo (by omega)]
      simp [u, boxCorrection, Ne.symm e, ib.symm]

/-- For symmetric input, isolate the right endpoint when moving back
through the boxes. This is the reversed support-elimination step. -/
theorem StairPath.isolate_word {k : ℕ} {A : Square n} (path : StairPath n k A)
    (S : Square n) (hs : Sᵀ = S) (clock : ℕ → ℕ) :
    ∃ (T : Square n) (bs : List (PlannedBox n)),
      bs.length = k ∧
      (∀ (j : Nat) (h : j < bs.length), (bs[j]).a.val = j ∧
        (bs[j]).b.val = j+1 ∧ (bs[j]).time = clock j) ∧ Tᵀ = T ∧
      (∀ a i : Fin n, a.val = k → i.val < k → T a i = 0) ∧
      (∀ a j : Fin n, k < a.val → T a j = (A * S * Aᵀ) a j) ∧
      execute BoxOp.action (bs.flatMap PlannedBox.ops) T = S := by
  let U := A * S * Aᵀ
  let v : Fin n → ZMod 2 := fun i => ∑ a, if a.val = k then U a i else 0
  obtain ⟨E,bs,len,loc,back,sym,out,control⟩ := path.phase_word v clock
  refine ⟨U + E,bs,len,loc,?_,?_,?_,back S⟩
  · simp [U, transpose_mul, hs, sym, Matrix.mul_assoc]
  · intro a i ha hi
    have e : v i = U a i := by
      unfold v
      rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro b _ ne
        simp [show b.val ≠ k by omega]
      · simp
    rw [Matrix.add_apply, control a i ha hi, e, CharTwo.add_self_eq_zero]
  · intro a j ha
    rw [Matrix.add_apply, out a j ha, add_zero]

end LineReduction

/- TraceRound -/
open Matrix
namespace LineReduction
variable {n : ℕ}

theorem StairPath.spectator_sparse {k : ℕ} {A : Square n} (path : StairPath n k A)
    (v : Fin n → ZMod 2) (hz : ∀ i, i.val ≤ k → v i = 0) :
    A *ᵥ v = v := by
  induction path with
  | start => simp
  | step _ a b lo hi box ih =>
    rw [← mulVec_mulVec, ih (fun i hi => hz i (by omega))]
    have va := hz a (by omega)
    have vb := hz b (by omega)
    have ea : xorGate a b *ᵥ v = v := by
      funext i
      rw [xor_entry,va]
      simp
    have eb : xorGate b a *ᵥ v = v := by
      funext i
      rw [xor_entry,vb]
      simp
    cases box <;> simp [boxX,← mulVec_mulVec,ea,eb]

def Isolated (S : Square n) (limit : ℕ) : Prop :=
  ∀ i j : Fin n, limit ≤ i.val → i ≠ j → S i j = 0

theorem two_endpoints_word (S : Square n) (sym : Sᵀ = S) (k : ℕ) (b : Fin n)
    (hb : b.val = k+1) (sparse : Isolated S (k+2)) (clock : ℕ → ℕ) :
    ∃ (T : Square n) (bs : List (PlannedBox n)),
      bs.length = k ∧
      (∀ (j : ℕ) (h : j < bs.length), (bs[j]).a.val = j ∧
        (bs[j]).b.val = j+1 ∧ (bs[j]).time = clock j) ∧ Tᵀ = T ∧
      (∀ a i : Fin n, a.val = k → i.val < k → T a i = 0 ∧ T b i = 0) ∧
      Isolated T (k+2) ∧ execute BoxOp.action (bs.flatMap PlannedBox.ops) T = S := by
  obtain ⟨A,path,h⟩ := staircase_prefix (fun i => S i b) k (by omega)
  obtain ⟨T,bs,len,loc,ht,hz,hu,back⟩ := path.isolate_word S sym clock
  have sa : (A * S * Aᵀ)ᵀ = A * S * Aᵀ := by
    simp [transpose_mul, sym, Matrix.mul_assoc]
  refine ⟨T,bs,len,loc,ht,?_,?_,back⟩
  · intro a i ha hi
    refine ⟨hz a i ha hi, ?_⟩
    rw [hu b i (by omega), ← transpose_apply (A * S * Aᵀ) i b, sa, path.spectator_col b (by omega)]
    exact h i hi
  · intro i j hi ne
    have e : ∀ r, r.val ≤ k → S r i = 0 := by
      intro r hr
      rw [← transpose_apply S i r,sym]
      exact sparse i r hi (by omega)
    rw [hu i j (by omega), ← transpose_apply (A * S * Aᵀ) j i, sa,
      path.spectator_col i (by omega), path.spectator_sparse _ e]
    change S j i = 0
    rw [← transpose_apply S i j,sym]
    exact sparse i j hi ne
end LineReduction

/- EdgeWord -/
open Matrix
namespace LineReduction
variable {n : ℕ}

/-- Clear the mutual edge and retain the optional CZ gate that restores it. -/
theorem remove_pair_word (T : Square n) (sym : Tᵀ = T) (a b : Fin n)
    (adj : lineAdjacent a b) (time : ℕ) :
    ∃ (D : Square n) (ops : List (BoxOp n)), Dᵀ = D ∧ D a b = 0 ∧
      (∀ i j : Fin n, i ≠ a → i ≠ b → D i j = T i j) ∧
      (ops = [] ∨ ops = [.gate ⟨time,(a,b),false⟩]) ∧
      execute BoxOp.action ops D = T := by
  have ne : a ≠ b := by
    unfold lineAdjacent at adj
    intro e
    subst b
    omega
  by_cases hz : T a b = 0
  · exact ⟨T, [], sym, hz, by simp, Or.inl rfl, rfl⟩
  have bit : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  refine ⟨edge a b + T, [.gate ⟨time,(a,b),false⟩], ?_, ?_, ?_, Or.inr rfl, ?_⟩
  · simp [edge, transpose_single, sym, add_comm]
  · simp [edge, ne.symm, bit _ hz, CharTwo.add_self_eq_zero]
  · intro i j ia ib
    simp [edge, ia.symm, ib.symm]
  · have cancel : edge a b + edge a b = 0 := by
      ext i j
      exact CharTwo.add_self_eq_zero (edge a b i j)
    simp [execute, BoxOp.action, TimedGate.action, layerAction, edges, layerX,
      ← add_assoc, cancel]
end LineReduction

/- RoundClear -/
open Matrix
namespace LineReduction
variable {n : ℕ}

theorem round_word (S : Square n) (sym : Sᵀ = S) (k : ℕ) (hk : k+2 ≤ n)
    (sparse : Isolated S (k+2)) (clock : ℕ → ℕ) :
    ∃ (D : Square n) (bs : List (PlannedBox n)) (last : List (BoxOp n)),
      bs.length = k ∧
      (∀ (j : ℕ) (h : j < bs.length), (bs[j]).a.val = j ∧
        (bs[j]).b.val = j+1 ∧ (bs[j]).time = clock j) ∧
      (last = [] ∨ last = [.gate ⟨3*(clock k)+2,(⟨k,by omega⟩,⟨k+1,by omega⟩),false⟩]) ∧
      Dᵀ = D ∧ Isolated D k ∧
      execute BoxOp.action (bs.flatMap PlannedBox.ops ++ last) D = S := by
  let a : Fin n := ⟨k,by omega⟩
  let b : Fin n := ⟨k+1,by omega⟩
  have av : a.val = k := rfl
  have bv : b.val = k+1 := rfl
  obtain ⟨T,bs,len,loc,ht,hz,prv,back⟩ := two_endpoints_word S sym k b bv sparse clock
  obtain ⟨D,last,hd,dab,keep,form,undo⟩ := remove_pair_word T ht a b (Or.inl (by omega)) (3*(clock k)+2)
  refine ⟨D,bs,last,len,loc,form,hd,?_,?_⟩
  · intro i j hi ne
    have flip (i j : Fin n) : D i j = D j i := by rw [← transpose_apply D j i,hd]
    by_cases h : k+2 ≤ i.val
    · rw [keep i j (by omega) (by omega)]
      exact prv i j h ne
    by_cases h' : k+2 ≤ j.val
    · rw [flip]
      rw [keep j i (by omega) (by omega)]
      exact prv j i h' ne.symm
    by_cases ja : j = a
    · have e : i = b := by omega
      rw [e, ja, flip, dab]
    by_cases jb : j = b
    · have e : i = a := by omega
      rw [e, jb, dab]
    have hj : j.val < k := by omega
    rw [flip,keep j i ja jb,← transpose_apply T i j,ht]
    rcases show i = a ∨ i = b by omega with e | e
    · rw [e]; exact (hz a j av hj).1
    · rw [e]; exact (hz a j av hj).2
  · rw [execute_append,undo,back]
end LineReduction

/- TraceClock -/
namespace LineReduction
variable {n : ℕ}

structure TraceBox (n : ℕ) where
  round : ℕ
  a : Fin n
  b : Fin n
  kind : Option (StairBox × ZMod 2)

def TraceBox.time (u : TraceBox n) : ℕ := 2 * u.round + u.a.val

def TraceBox.ops (u : TraceBox n) : List (BoxOp n) :=
  match u.kind with
  | none => [.gate ⟨3*u.time+2,(u.a,u.b),false⟩]
  | some (kind,bit) => (PlannedBox.mk u.time u.a u.b bit kind).ops

def TraceBox.Before (u v : TraceBox n) : Prop :=
  u.round < v.round ∨ u.round = v.round ∧ u.a.val < v.a.val

theorem TraceBox.supports (u : TraceBox n) (i : BoxOp n) (hi : i ∈ u.ops) :
    (i.support.1 = u.a ∨ i.support.1 = u.b) ∧
      (i.support.2 = u.a ∨ i.support.2 = u.b) ∧
      3*u.time ≤ i.time ∧ i.time < 3*u.time+3 := by
  cases hk : u.kind with
  | none =>
    obtain rfl : i = BoxOp.gate ⟨3*u.time+2,(u.a,u.b),false⟩ := by
      simpa [ops,hk] using hi
    simp [BoxOp.support,BoxOp.time]
  | some p =>
    obtain ⟨kind,bit⟩ := p
    exact (PlannedBox.mk u.time u.a u.b bit kind).supports i (by simpa [ops,hk] using hi)

theorem TraceBox.ordered (u : TraceBox n) : u.ops.Pairwise (fun a b => a.time < b.time) := by
  cases hk : u.kind with
  | none => simp [ops,hk]
  | some p =>
    obtain ⟨kind,bit⟩ := p
    simpa [ops,hk] using (PlannedBox.mk u.time u.a u.b bit kind).ordered

theorem TraceBox.gates (u : TraceBox n) (h : lineAdjacent u.a u.b)
    (g : TimedGate n) (hg : BoxOp.gate g ∈ u.ops) :
    lineAdjacent g.wire.1 g.wire.2 ∧ g.slot % 3 ≠ 1 := by
  cases hk : u.kind with
  | none =>
    obtain rfl : g = ⟨3*u.time+2,(u.a,u.b),false⟩ := by simpa [ops,hk] using hg
    exact ⟨h,by dsimp; omega⟩
  | some p =>
    obtain ⟨kind,bit⟩ := p
    exact (PlannedBox.mk u.time u.a u.b bit kind).gates h g (by simpa [ops,hk] using hg)

theorem TraceBox.separated {u v : TraceBox n}
    (order : u.Before v) (clock : v.time ≤ u.time) :
    v.a.val + 1 < u.a.val := by
  unfold Before at order
  unfold time at clock
  rcases order with h | ⟨h,j⟩ <;> omega

theorem TraceBox.op_disjoint {u v : TraceBox n} (h : u.Before v)
    (hv : v.a.val+1 = v.b.val)
    {i j : BoxOp n} (hi : i ∈ u.ops) (hj : j ∈ v.ops) (clock : j.time ≤ i.time)
    (hu : u.a.val+1 = u.b.val) : lineDisjoint i.support j.support := by
  obtain ⟨ia,ib,it,iu⟩ := u.supports i hi
  obtain ⟨ja,jb,jt,ju⟩ := v.supports j hj
  have sep := TraceBox.separated h (by omega)
  have no (p q : Fin n) (hp : p = u.a ∨ p = u.b) (hq : q = v.a ∨ q = v.b) : p ≠ q := by
    rintro rfl
    rcases hp with e | e <;> rcases hq with f | f <;>
      have eq := congrArg Fin.val (e.symm.trans f) <;> omega
  exact ⟨no _ _ ia ja,no _ _ ia jb,no _ _ ib ja,no _ _ ib jb⟩

theorem trace_parallel (bs : List (TraceBox n)) (k : ℕ)
    (time : ∀ b ∈ bs, b.time < k)
    (adj : ∀ b ∈ bs, b.a.val + 1 = b.b.val)
    (order : bs.Pairwise TraceBox.Before)
    {S : Square n} {d : ℕ} (r : Ready S d) :
    Ready (execute BoxOp.action (bs.flatMap TraceBox.ops) S) (2*k+d) := by
  have hOrd : bs.Pairwise (fun u v => u.Before v ∧
      u.a.val+1 = u.b.val ∧ v.a.val+1 = v.b.val) := by
    induction bs with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      have ⟨front,tail⟩ := List.pairwise_cons.mp order
      exact List.pairwise_cons.mpr ⟨
        fun y hy => ⟨front y hy,adj x (by simp),adj y (List.mem_cons_of_mem _ hy)⟩,
        ih (fun y hy => time y (List.mem_cons_of_mem _ hy))
          (fun y hy => adj y (List.mem_cons_of_mem _ hy)) tail⟩
  have pair : (bs.flatMap TraceBox.ops).Pairwise
      (fun a b => b.time ≤ a.time → lineDisjoint a.support b.support) := by
    rw [List.pairwise_flatMap]
    refine ⟨?_,?_⟩
    · intro u _
      exact u.ordered.imp fun {_ _} lt le => (Nat.not_le_of_lt lt le).elim
    · exact hOrd.imp fun {_ _} ⟨o,hu,hv⟩ _ hi _ hj clock =>
        TraceBox.op_disjoint o hv hi hj clock hu
  have gates (g : TimedGate n) (hg : BoxOp.gate g ∈ bs.flatMap TraceBox.ops) :=
    let ⟨b,hb,hm⟩ := List.mem_flatMap.mp hg
    b.gates (Or.inl (adj b hb)) g hm
  refine free_clock _ k ?_ (pair.imp fun {_ _} h lt => h lt.le)
    (pair.imp fun {_ _} h e => h (by rw [e])) (fun g hg => (gates g hg).1)
    (fun g hg => (gates g hg).2) r
  intro i hi
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hi
  have x := time b hb
  have y := (b.supports i hm).2.2.2
  omega

def tagRound (r : ℕ) (p : PlannedBox n) : TraceBox n :=
  ⟨r,p.a,p.b,some (p.kind,p.bit)⟩

theorem tagRound_ops (r : ℕ) (ps : List (PlannedBox n))
    (h : ∀ p ∈ ps, p.time = 2*r+p.a.val) :
    (ps.map (tagRound r)).flatMap TraceBox.ops = ps.flatMap PlannedBox.ops := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.flatMap_cons,ih (fun q hq => h q (by simp [hq]))]
    have e : (tagRound r p).ops = p.ops := by
      simp [TraceBox.ops,TraceBox.time,tagRound,PlannedBox.ops,h p (by simp)]
    rw [e]

theorem tagRound_order (r : ℕ) (ps : List (PlannedBox n))
    (h : ∀ j : ℕ, ∀ bound : j < ps.length, ps[j].a.val = j) :
    (ps.map (tagRound r)).Pairwise TraceBox.Before := by
  rw [List.pairwise_map]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  apply Or.inr
  exact ⟨rfl,by change ps[i].a.val < ps[j].a.val; rw [h i hi,h j hj]; exact lt⟩

theorem tagRound_mem (r : ℕ) (ps : List (PlannedBox n))
    (h : ∀ j : ℕ, ∀ bound : j < ps.length, ps[j].a.val = j ∧ ps[j].b.val = j+1)
    (q : TraceBox n) (hq : q ∈ ps.map (tagRound r)) :
    q.round = r ∧ q.a.val < ps.length ∧ q.a.val+1 = q.b.val := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
  obtain ⟨a,b⟩ := h i hi
  simp [tagRound,a,b,hi]

end LineReduction

/- WithinBlock -/
open Matrix
namespace LineReduction
variable {n : ℕ}

theorem within_trace (limit r : ℕ) (lim : 2*r+limit ≤ n)
    (S : Square n) (sym : Sᵀ = S) (sparse : Isolated S limit) :
    ∃ (D : Square n) (bs : List (TraceBox n)),
      Dᵀ = D ∧ (∀ i j : Fin n, i ≠ j → D i j = 0) ∧
      bs.Pairwise TraceBox.Before ∧
      (∀ u ∈ bs, r ≤ u.round ∧ u.a.val+1 = u.b.val ∧ u.time < n-1) ∧
      execute BoxOp.action (bs.flatMap TraceBox.ops) D = S := by
  by_cases small : limit ≤ 1
  · refine ⟨S,[],sym,?_,by simp,by simp,rfl⟩
    intro i j h
    by_cases e : limit ≤ i.val
    · exact sparse i j e h
    have q : limit ≤ j.val := by omega
    rw [← transpose_apply S j i,sym]
    exact sparse j i q h.symm
  let k := limit - 2
  let clk := fun j : ℕ => 2*r+j
  have lk : k+2 = limit := by omega
  obtain ⟨T,ps,last,len,loc,form,st,sp,back⟩ := round_word S sym k (by omega) (by rwa [lk]) clk
  obtain ⟨D,ts,sd,d0,tail,tprops,action⟩ :=
    within_trace k (r+1) (by omega) T st sp
  let z : TraceBox n := ⟨r,⟨k,by omega⟩,⟨k+1,by omega⟩,none⟩
  let tailBox := if last.isEmpty then [] else [z]
  have last_eq : tailBox.flatMap TraceBox.ops = last := by
    rcases form with e | e
    · simp [tailBox,e]
    · simp [tailBox,e,z,TraceBox.ops,TraceBox.time,clk]
  let us := ps.map (tagRound r) ++ tailBox
  have tagged (u : TraceBox n) (hp : u ∈ ps.map (tagRound r)) :=
    tagRound_mem r ps (fun j hj => ⟨(loc j hj).1,(loc j hj).2.1⟩) u hp
  have last_mem (u : TraceBox n) (h : u ∈ tailBox) : u = z := by
    unfold tailBox at h
    split at h
    · simp at h
    · simpa using h
  have inside : ∀ u ∈ us, u.round = r ∧ u.a.val ≤ k ∧ u.a.val+1 = u.b.val := by
    intro u hu
    rcases List.mem_append.mp hu with hp | hp
    · obtain ⟨eq,lt,adj⟩ := tagged u hp
      exact ⟨eq,by omega,adj⟩
    · rw [last_mem u hp]
      simp [z]
  have so : us.Pairwise TraceBox.Before := by
    apply List.pairwise_append.mpr
    refine ⟨tagRound_order r ps (fun j hj => (loc j hj).1),?_,?_⟩
    · unfold tailBox
      split <;> simp
    · intro u hu v hv
      rw [last_mem v hv]
      obtain ⟨e,lt,_⟩ := tagged u hu
      exact Or.inr ⟨e,by change _ < k; omega⟩
  have ob : us.flatMap TraceBox.ops = ps.flatMap PlannedBox.ops ++ last := by
    unfold us
    rw [List.flatMap_append,last_eq,tagRound_ops]
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨a,_,t⟩ := loc j hj
    rw [a,t]
  refine ⟨D,us++ts,sd,d0,List.pairwise_append.mpr ⟨so,tail,?_⟩,?_,?_⟩
  · intro u hu v hv
    exact Or.inl (by have := (inside u hu).1; have := (tprops v hv).1; omega)
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨a,b,c⟩ := inside u hu
      exact ⟨a.ge,c,by unfold TraceBox.time; omega⟩
    · obtain ⟨a,b,c⟩ := tprops u hu
      exact ⟨by omega,b,c⟩
  · rw [List.flatMap_append,execute_append,ob,action,back]
termination_by limit
decreasing_by omega

theorem within_block (S : Square n) (sym : Sᵀ = S) : Ready S (2*(n-1)) := by
  obtain ⟨D,bs,hd,diag,order,props,eq⟩ := within_trace n 0 (by omega) S sym
    (fun i _ h _ => (Nat.not_le_of_lt i.isLt h).elim)
  have d : Ready D 0 := by
    have z := add_diagonal (empty_graph n 0) hd diag
    simpa using z
  have r := trace_parallel bs (n-1) (fun u hu => (props u hu).2.2)
    (fun u hu => (props u hu).2.1) order d
  simpa [eq] using r
theorem tableau_parallel (U : LineTableau n)
    (hu : U ∈ symplecticGroup (Fin n) (ZMod 2)) :
    ∃ V W : LineTableau n, lineSynthesizable (2*(n-1)) V ∧
      linePreservesZeroStateSubspace W ∧ V = U * W :=
  via_graph U hu within_block

theorem target_up_to_eleven (hn : n ≤ 11) (U : LineTableau n)
    (hu : U ∈ symplecticGroup (Fin n) (ZMod 2)) :
    ∃ V W : LineTableau n, lineSynthesizable (n+(n+1)/2+3) V ∧
      linePreservesZeroStateSubspace W ∧ V = U * W := by
  obtain ⟨V,W,hv,hw,e⟩ := tableau_parallel U hu
  exact ⟨V,W,synth_mono hv (by omega),hw,e⟩
end LineReduction

/- Sort -/
namespace LineReduction
variable {n : ℕ}

def Moves (g : Matching n) (a b : Fin n → ℕ) : Prop :=
  Legal g ∧ (∀ p ∈ g, b p.1 = a p.2 ∧ b p.2 = a p.1) ∧
  (∀ i, (∀ p ∈ g, i ≠ p.1 ∧ i ≠ p.2) → b i = a i)

namespace OddEven

def step (n t : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 2 = t % 2 then
    if i + 1 < n then min (a i) (a (i + 1)) else a i
  else if 0 < i then max (a (i - 1)) (a i) else a i

def go (n : ℕ) (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => a
  | t + 1 => step n t (go n a t)

noncomputable def swaps (n t : ℕ) (a : ℕ → ℕ) : Matching n :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1.val + 1 = p.2.val ∧ p.1.val % 2 = t % 2 ∧ a p.2 < a p.1)).toList

theorem mem_swaps (t : ℕ) (a : ℕ → ℕ) (p : Fin n × Fin n) :
    p ∈ swaps n t a ↔ p.1.val + 1 = p.2.val ∧ p.1.val % 2 = t % 2 ∧ a p.2 < a p.1 := by
  simp [swaps]

theorem legal_swaps (n t : ℕ) (a : ℕ → ℕ) : Legal (swaps n t a) := by
  constructor
  · intro p hp
    exact Or.inl ((mem_swaps t a p).mp hp).1
  · have hn : (swaps n t a).Nodup := Finset.nodup_toList _
    apply hn.imp_of_mem
    intro p q hp hq he
    obtain ⟨h₁, h₂, _⟩ := (mem_swaps t a p).mp hp
    obtain ⟨h₃, h₄, _⟩ := (mem_swaps t a q).mp hq
    have h : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra! h
      exact he (Prod.ext h.1 h.2)
    unfold lineDisjoint
    omega

theorem move_step (n t : ℕ) (a : ℕ → ℕ) :
    Moves (swaps n t a) (fun i => a i) (fun i => step n t a i) := by
  refine ⟨legal_swaps n t a, ?_, ?_⟩
  · intro p hp
    obtain ⟨h, ht, ha⟩ := (mem_swaps t a p).mp hp
    have hm : p.2.val % 2 ≠ t % 2 := by omega
    have e : p.2.val - 1 = p.1.val := by omega
    simp [step, ht, h, hm, show 0 < p.2.val by omega, e, min_eq_right ha.le, max_eq_left ha.le]
  · intro i hi
    change step n t a i = a i
    unfold step
    split
    · rename_i ht
      split
      · rename_i hh
        apply min_eq_left
        by_contra! e
        have hm := (mem_swaps t a (i, ⟨i.val + 1, hh⟩)).mpr ⟨rfl, ht, e⟩
        exact (hi _ hm).1 rfl
      · rfl
    · rename_i ht
      split
      · rename_i hh
        apply max_eq_right
        by_contra! e
        have hm := (mem_swaps t a (⟨i.val - 1, by omega⟩, i)).mpr
          ⟨show i.val - 1 + 1 = i.val by omega, show (i.val - 1) % 2 = t % 2 by omega, e⟩
        exact (hi _ hm).2 rfl
      · rfl

def pref (a : ℕ → ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pref a z k + if a k ≤ z then 1 else 0

theorem idle (a : ℕ → ℕ) (z n t k : ℕ) (hk : k ≤ n)
    (off : k = n ∨ k % 2 = t % 2) :
    pref (step n t a) z k = pref a z k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      have h : step n t a 0 = a 0 := by
        unfold step
        split_ifs <;> first | rfl | omega
      simp [pref, h]
    | i + 2 =>
      by_cases h : i % 2 = t % 2
      · rw [pref, pref, ih i (by omega) (by omega) (Or.inr h), pref, pref]
        have h' : (i+1) % 2 ≠ t % 2 := by omega
        simp only [step, h, h', ite_true, ite_false, show i + 1 < n by omega,
          show 0 < i + 1 by omega, Nat.add_sub_cancel_right]
        split_ifs <;> omega
      · have hn : ¬ i + 1 + 1 < n := by omega
        have h' : (i + 1) % 2 = t % 2 := by omega
        rw [pref, ih (i+1) (by omega) (by omega) (Or.inr h'), pref]
        simp [step, h', hn, pref]

theorem active (a : ℕ → ℕ) (z n t i : ℕ) (hk : i + 1 < n)
    (on : i % 2 = t % 2) :
    pref (step n t a) z (i+1) = min (pref a z i + 1) (pref a z (i+2)) := by
  rw [pref, idle a z n t i (by omega) (Or.inr on), pref, pref]
  simp only [step, on, hk, ite_true]
  split_ifs <;> omega

theorem total (a : ℕ → ℕ) (n z t : ℕ) :
    pref (go n a t) z n = pref a z n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [go, idle _ _ _ _ _ le_rfl (Or.inl rfl), ih]

theorem bounds (a : ℕ → ℕ) (z k n : ℕ) (hk : k ≤ n) :
    pref a z k ≤ k ∧ pref a z k ≤ pref a z n ∧ pref a z n + k ≤ pref a z k + n := by
  induction n, hk using Nat.le_induction with
  | base =>
    have h : pref a z k ≤ k := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => rw [pref]; split <;> omega
    omega
  | succ j _ ih => rw [pref]; split <;> omega

-- At a cut not just updated the doubled lower bound may lag by one.
theorem progress (a : ℕ → ℕ) (n z t k : ℕ) (hk : k ≤ n)
    (h₁ : pref (go n a t) z k < k)
    (h₂ : pref (go n a t) z k < pref a z n) :
    t + k + pref a z n ≤
      2 * pref (go n a t) z k + n + (if k % 2 = t % 2 then 0 else 1) := by
  induction t generalizing k with
  | zero =>
    rw [go]
    have h := bounds a z k n hk
    omega
  | succ t ih =>
    have hn : k ≠ n := by
      rintro rfl
      rw [total] at h₂
      omega
    rw [go] at h₁ h₂ ⊢
    by_cases h : k % 2 = t % 2
    · rw [idle _ _ _ _ _ hk (Or.inr h)] at h₁ h₂ ⊢
      have h' := ih k hk h₁ h₂
      simp only [h, ite_true, show t % 2 ≠ (t+1) % 2 by omega, ite_false] at h' ⊢
      omega
    · cases k with
      | zero => omega
      | succ i =>
        have ha := active (go n a t) z n t i (by omega) (by omega)
        rw [ha] at h₁ h₂ ⊢
        have h₃ := ih i (by omega)
        have h₄ := ih (i+2) (by omega)
        simp only [show i % 2 = t % 2 by omega, show (i+2) % 2 = t % 2 by omega,
          show (i+1) % 2 = (t+1) % 2 by omega, ite_true] at h₃ h₄ ⊢
        rcases le_total (pref (go n a t) z i + 1) (pref (go n a t) z (i+2)) with e|e
        · specialize h₃ (by omega) (by omega)
          omega
        · specialize h₄ (by omega) (by omega)
          omega

theorem sorted (a : ℕ → ℕ) (n : ℕ) :
    Monotone (fun i : Fin n => go n a n i) := by
  intro i j hij
  change go n a n i ≤ go n a n j
  by_contra! h
  let b := go n a n
  let z := b j
  have h₁ : pref b z (i.val+1) < i.val+1 := by
    have hi : ¬ b i ≤ z := not_le.mpr h
    rw [pref, ite_eq_right hi]
    have := (bounds b z i.val n i.isLt.le).1
    omega
  have h₂ : pref b z (i.val+1) < pref a z n := by
    have hlt : i.val < j.val := by
      have hne : i ≠ j := by intro e; subst j; omega
      exact (lt_of_le_of_ne hij (fun e => hne (Fin.ext e)))
    have hj : pref b z (j.val + 1) = pref b z j.val + 1 := by
      rw [pref, ite_eq_left (le_refl _)]
    have hpre := (bounds b z (i.val+1) j.val hlt).2.1
    have hpost := (bounds b z (j.val+1) n j.isLt).2.1
    have he : pref b z n = pref a z n := total a n z n
    omega
  have e := progress a n z n (i.val+1) i.isLt h₁ h₂
  change n + (i.val + 1) + pref a z n ≤
    2 * pref b z (i.val + 1) + n + (if (i.val+1) % 2 = n % 2 then 0 else 1) at e
  split at e <;> omega

end OddEven

theorem sort_labels (a : Fin n → ℕ) :
    ∃ states : ℕ → Fin n → ℕ, ∃ layers : ℕ → Matching n,
      states 0 = a ∧ Monotone (states n) ∧
      ∀ t, Moves (layers t) (states t) (states (t+1)) := by
  let startLayer : ℕ → ℕ := fun i => if h : i < n then a ⟨i, h⟩ else 0
  refine ⟨fun t i => OddEven.go n startLayer t i,
    fun t => OddEven.swaps n t (OddEven.go n startLayer t), ?_,
    OddEven.sorted startLayer n, fun t => OddEven.move_step n t (OddEven.go n startLayer t)⟩
  funext i
  simp [OddEven.go, startLayer]

end LineReduction

/- SortStrict -/
namespace LineReduction

theorem strict_sort_labels {n : ℕ} (a : Fin n → ℕ) :
    ∃ states : ℕ → Fin n → ℕ, ∃ layers : ℕ → Matching n,
      states 0 = a ∧ Monotone (states n) ∧
      ∀ t, Moves (layers t) (states t) (states (t+1)) ∧
        ∀ p ∈ layers t, p.1 < p.2 ∧ states t p.2 < states t p.1 := by
  let startLayer : ℕ → ℕ := fun i => if h : i < n then a ⟨i, h⟩ else 0
  refine ⟨fun t i => OddEven.go n startLayer t i,
    fun t => OddEven.swaps n t (OddEven.go n startLayer t), ?_,
    OddEven.sorted startLayer n, fun t =>
      ⟨OddEven.move_step n t (OddEven.go n startLayer t), ?_⟩⟩
  · funext i
    simp [OddEven.go, startLayer]
  · intro p hp
    obtain ⟨h, _, he⟩ := (OddEven.mem_swaps t _ p).mp hp
    exact ⟨show p.1.val < p.2.val by omega, he⟩
end LineReduction

/- PivotDefs -/
open Matrix
namespace LineReduction
variable {m n : ℕ}

def UnitLower (A : Square n) : Prop :=
  (∀ i, A i i = 1) ∧ ∀ i j, i < j → A i j = 0

def PartialPerm (P : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  (∀ i j k, P i j ≠ 0 → P i k ≠ 0 → j = k) ∧
  (∀ i j k, P j i ≠ 0 → P k i ≠ 0 → j = k)

end LineReduction

/- Residual -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

def pivotBox (a b : Fin n) (x : ZMod 2) : Square n :=
  (1 : Square n).submatrix id (Equiv.swap a b) + single a a x

theorem pivot_factor (a b : Fin n) (hab : a.val + 1 = b.val)
    (L : Square n) (hl : UnitLower L) :
    ∃ L' : Square n, UnitLower L' ∧
      xorGate b a * L = L' * pivotBox a b (1 + L b a) := by
  have lt : a < b := by omega
  have ne := lt.ne
  let M := xorGate b a * L
  have row (j : Fin n) : M a j = L a j + L b j := by
    simp [M, xorGate, Matrix.add_mul, single_mul_apply_same]
  have other (i j : Fin n) (h : i ≠ a) : M i j = L i j := by
    simp [M, xorGate, Matrix.add_mul, single_mul_apply_of_ne _ _ _ _ _ h L]
  let x := 1 + L b a
  let N : Square n := of fun i j =>
    if j = a then M i b else if j = b then M i a + M i b * x else M i j
  refine ⟨N, ⟨?_, ?_⟩, ?_⟩
  · intro i
    by_cases ha : i = a
    · subst i
      simp [N, row, hl.2 a b lt, hl.1]
    by_cases hb : i = b
    · subst i
      simp [N, ne.symm, other _ _ ne.symm, hl.1, x, add_left_comm (L b a), CharTwo.add_self_eq_zero]
    simp [N, ha, hb, other _ _ ha, hl.1]
  · intro i j hij
    by_cases ha : i = a
    · subst i
      by_cases hj : j = b
      · subst j
        simp [N, ne.symm, row, hl.1, hl.2 a b lt, x, CharTwo.add_self_eq_zero]
      have hbj : b < j := by omega
      simp [N, hij.ne.symm, hj, row, hl.2 _ _ hij, hl.2 _ _ hbj]
    by_cases ja : j = a
    · subst j
      simp [N, other _ _ ha, hl.2 _ _ (hij.trans lt)]
    by_cases jb : j = b
    · subst j
      have hia : i < a := by omega
      simp [N, ne.symm, other _ _ ha, hl.2 _ _ hia, hl.2 _ _ hij]
    simp [N, ja, jb, other _ _ ha, hl.2 _ _ hij]
  · ext i j
    change M i j = _
    rw [pivotBox, Matrix.mul_add, Matrix.add_apply]
    have col : (N * (1 : Square n).submatrix id (Equiv.swap a b)) i j =
        N i (Equiv.swap a b j) := by simp [mul_apply, Matrix.one_apply]
    rw [col]
    by_cases ja : j = a
    · subst j
      rw [mul_single_apply_same]
      simp [N, ne.symm, x, CharTwo.add_self_eq_zero, add_assoc]
    rw [mul_single_apply_of_ne _ _ _ _ _ ja N, add_zero]
    by_cases jb : j = b
    · subst j
      simp [N]
    simp [Equiv.swap_apply_of_ne_of_ne ja jb, N, ja, jb]
end LineReduction

/- PivotMove -/
open Matrix
namespace LineReduction
variable {n m : ℕ}
abbrev Rect (n m : ℕ) := Matrix (Fin n) (Fin m) (ZMod 2)

theorem move_box (a b : Fin n) (x : ZMod 2)
    (P : Rect n m) (hp : PartialPerm P)
    (inv : ∀ j k, P a j ≠ 0 → P b k ≠ 0 → j < k)
    (live : ∃ k, P b k ≠ 0) :
    ∃ R : Square m, UnitLower R ∧
      pivotBox a b x * P = P.submatrix (Equiv.swap a b) id * R := by
  let Q := P.submatrix (Equiv.swap a b) id
  have f (i : Fin n) (j : Fin m) :
      (pivotBox a b x * P) i j = Q i j + (single a a x * P) i j := by
    rw [pivotBox, Matrix.add_mul, Matrix.add_apply]
    have eq : (1 : Square n).submatrix id (Equiv.swap a b) =
        (1 : Square n).submatrix (Equiv.swap a b) id := by
      ext u v
      simp [Matrix.one_apply]
      by_cases h : u = Equiv.swap a b v
      · subst u; simp
      · have hn : Equiv.swap a b u ≠ v := fun he => h (by simpa using congrArg (Equiv.swap a b) he)
        simp [h, hn]
    rw [eq]
    simp [mul_apply, Matrix.one_apply, Q]
  by_cases h : ∃ j, P a j ≠ 0
  · obtain ⟨j, hj⟩ := h
    obtain ⟨k, hk⟩ := live
    have kj := inv j k hj hk
    have one (v : ZMod 2) (hv : v ≠ 0) : v = 1 := by
      have z : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
      exact z v hv
    have ck (i : Fin n) : Q i k = if i = a then 1 else 0 := by
      by_cases e : i = a
      · subst i
        simp [Q, one _ hk]
      rw [ite_eq_right e]
      change P (Equiv.swap a b i) k = 0
      by_contra hn
      have eq := hp.2 k _ _ hn hk
      exact e (by simpa using congrArg (Equiv.swap a b) eq)
    refine ⟨1 + single k j x, ⟨?_, ?_⟩, ?_⟩
    · intro i
      simp [Matrix.single_apply]
      intros; exfalso; omega
    · intro i l hil
      simp [Matrix.single_apply, hil.ne]
      intro hki hjl; exact (kj.not_ge (by rw [hki, hjl]; exact hil.le)).elim
    · ext i l
      rw [f, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
      change Q i l + _ = Q i l + (Q * single k j x) i l
      congr 1
      by_cases ia : i = a <;> by_cases lj : l = j
      · subst i l
        rw [single_mul_apply_same, mul_single_apply_same, ck, ite_eq_left rfl, one _ hj, mul_one, one_mul]
      · subst i
        have z : P a l = 0 := by by_contra hn; exact lj (hp.1 _ _ _ hn hj)
        rw [single_mul_apply_same, mul_single_apply_of_ne _ _ _ _ _ lj Q, z, mul_zero]
      · subst l
        rw [single_mul_apply_of_ne _ _ _ _ _ ia P, mul_single_apply_same, ck, ite_eq_right ia, zero_mul]
      · rw [single_mul_apply_of_ne _ _ _ _ _ ia P, mul_single_apply_of_ne _ _ _ _ _ lj Q]
  · push Not at h
    refine ⟨1, ⟨by simp, fun i j hij => by simp [hij.ne]⟩, ?_⟩
    rw [Matrix.mul_one]
    ext i l
    rw [f]
    by_cases e : i = a
    · subst i
      rw [single_mul_apply_same, h, mul_zero, add_zero]
    rw [single_mul_apply_of_ne _ _ _ _ _ e P, add_zero]
end LineReduction

/- PivotStep -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

theorem UnitLower.mul {A B : Square n} (ha : UnitLower A) (hb : UnitLower B) :
    UnitLower (A * B) := by
  constructor
  · intro i
    rw [mul_apply, Finset.sum_eq_single i]
    · rw [ha.1, hb.1, one_mul]
    · intro j _ h
      rcases lt_or_gt_of_ne h with lt | gt
      · rw [hb.2 j i lt, mul_zero]
      · rw [ha.2 i j gt, zero_mul]
    · simp
  · intro i j h
    rw [mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge i k with lt | ge
    · rw [ha.2 i k lt, zero_mul]
    · rw [hb.2 k j (lt_of_le_of_lt ge h), mul_zero]

theorem PartialPerm.rows {P : Rect n m} (hp : PartialPerm P) (e : Equiv.Perm (Fin n)) :
    PartialPerm (P.submatrix e id) := by
  constructor
  · intro i j k u v
    exact hp.1 (e i) j k u v
  · intro i j k u v
    exact e.injective (hp.2 i (e j) (e k) u v)

private theorem empty_box (a b : Fin n) (x : ZMod 2) (P : Rect n m)
    (hz : ∀ j, P a j = 0) :
    pivotBox a b x * P = P.submatrix (Equiv.swap a b) id := by
  ext i j
  rw [pivotBox, Matrix.add_mul, Matrix.add_apply]
  have eq : (1 : Square n).submatrix id (Equiv.swap a b) =
      (1 : Square n).submatrix (Equiv.swap a b) id := by
    ext u v
    simp [Matrix.one_apply]
    by_cases h : u = Equiv.swap a b v
    · subst u
      simp
    · have he : Equiv.swap a b u ≠ v := fun e => h (by rw [← e, Equiv.swap_apply_self])
      simp [h, he]
  rw [eq]
  by_cases h : i = a
  · subst i
    rw [single_mul_apply_same]
    simp [mul_apply, Matrix.one_apply, hz]
  · rw [single_mul_apply_of_ne _ _ _ _ _ h P]
    simp [mul_apply, Matrix.one_apply]

theorem pivot_step (a b : Fin n) (hab : a.val + 1 = b.val)
    (L : Square n) (P : Rect n m) (R : Square m)
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R)
    (inv : ∀ j k, P a j ≠ 0 → P b k ≠ 0 → j < k)
    (live : ∃ k, P b k ≠ 0) :
    ∃ (L' : Square n) (R' : Square m), UnitLower L' ∧ UnitLower R' ∧
      xorGate b a * (L * P * R) = L' * P.submatrix (Equiv.swap a b) id * R' ∧
      ((∀ j, P a j = 0) → R' = R) := by
  obtain ⟨L', hl', eq⟩ := pivot_factor a b hab L hl
  have changeEq : xorGate b a * (L * P * R) =
      L' * (pivotBox a b (1 + L b a) * P) * R := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, eq, Matrix.mul_assoc L' (pivotBox _ _ _)]
  by_cases hz : ∀ j, P a j = 0
  · exact ⟨L', R, hl', hr, by rw [changeEq, empty_box _ _ _ P hz], fun _ => rfl⟩
  · obtain ⟨D, hd, e⟩ := move_box a b (1 + L b a) P hp inv live
    exact ⟨L', D * R, hl', hd.mul hr, by rw [changeEq, e]; simp only [Matrix.mul_assoc],
      fun h => (hz h).elim⟩
end LineReduction

/- ParallelPivot -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

def Labels (P : Rect n m) (a : Fin n → ℕ) : Prop :=
  (∀ i, a i ≤ m) ∧ ∀ i j, P i j ≠ 0 ↔ a i + j.val + 1 = m

def flipGates (g : Matching n) : Matching n := g.map Prod.swap

theorem reverse_legal {g : Matching n} (h : Legal g) : Legal (flipGates g) := by
  constructor
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (h.1 q hq).symm
  · apply List.pairwise_map.mpr
    exact h.2.imp fun {_ _} e => ⟨e.2.2.2, e.2.2.1, e.2.1, e.1⟩

theorem parallel_pivot (g : Matching n) (a b : Fin n → ℕ)
    (mv : Moves g a b) (strict : ∀ p ∈ g, p.1 < p.2 ∧ a p.2 < a p.1)
    (L : Square n) (P : Rect n m) (R : Square m)
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (lab : Labels P a) :
    ∃ (L' : Square n) (Q : Rect n m) (R' : Square m),
      UnitLower L' ∧ PartialPerm Q ∧ UnitLower R' ∧ Labels Q b ∧
      layerX (flipGates g) * (L * P * R) = L' * Q * R' ∧
      (∀ j, (∃ i, Q i j ≠ 0) ↔ ∃ i, P i j ≠ 0) ∧
      ((∀ p ∈ g, a p.1 = m) → R' = R) := by
  induction g generalizing b with
  | nil =>
    have e : b = a := funext fun i => mv.2.2 i (by simp)
    subst b
    exact ⟨L, P, R, hl, hp, hr, lab, by simp [layerX, flipGates], fun _ => Iff.rfl, fun _ => rfl⟩
  | cons p g ih =>
    obtain ⟨ha, hd⟩ := mv.1
    obtain ⟨sep, pair⟩ := List.pairwise_cons.mp hd
    obtain ⟨lt, inv⟩ := strict p (by simp)
    have adj := ha p (by simp)
    have ab : p.1.val + 1 = p.2.val := by unfold lineAdjacent at adj; omega
    let e := Equiv.swap p.1 p.2
    let c : Fin n → ℕ := b ∘ e
    have ca : c p.1 = a p.1 := by simp [c, e, (mv.2.1 p (by simp)).2]
    have cb : c p.2 = a p.2 := by simp [c, e, (mv.2.1 p (by simp)).1]
    have rest : Moves g a c := by
      refine ⟨⟨fun q h => ha q (by simp [h]), pair⟩, ?_, ?_⟩
      · intro q h
        obtain ⟨u,v,w,z⟩ := sep q h
        simp only [c, Function.comp_apply, e, Equiv.swap_apply_of_ne_of_ne u.symm w.symm,
          Equiv.swap_apply_of_ne_of_ne v.symm z.symm]
        exact mv.2.1 q (by simp [h])
      · intro i hi
        by_cases l : i = p.1
        · rwa [l]
        by_cases r : i = p.2
        · rwa [r]
        simp only [c, Function.comp_apply, e, Equiv.swap_apply_of_ne_of_ne l r]
        apply mv.2.2
        intro q hq; rcases List.mem_cons.mp hq with rfl | hm
        · exact ⟨l,r⟩
        · exact hi q hm
    obtain ⟨M, Q, N, hm, hq, hn, lc, eq, cols, keep⟩ :=
      ih c rest (fun q h => strict q (by simp [h]))
    have live : ∃ k, Q p.2 k ≠ 0 := by
      have bound := lab.1 p.1
      refine ⟨⟨m - 1 - a p.2, by omega⟩, (lc.2 _ _).mpr ?_⟩
      simp only [cb]
      omega
    have order (j k : Fin m) (hj : Q p.1 j ≠ 0) (hk : Q p.2 k ≠ 0) : j < k := by
      have x := (lc.2 _ _).mp hj
      have y := (lc.2 _ _).mp hk
      rw [ca] at x
      rw [cb] at y
      omega
    obtain ⟨M', N', hm', hn', step, fixed⟩ := pivot_step p.1 p.2 ab M Q N hm hq hn order live
    refine ⟨M', Q.submatrix e id, N', hm', hq.rows e, hn', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i
      simpa [c, e] using lc.1 (e i)
    · intro i j
      simpa [c, e] using lc.2 (e i) j

    · simp only [layerX, flipGates, List.map_cons, List.prod_cons]
      unfold layerX flipGates at eq
      rw [Matrix.mul_assoc, eq]
      exact step
    · intro j
      rw [← cols j]
      exact (e.surjective.exists (p := fun i => Q i j ≠ 0)).symm
    · intro all
      refine (fixed ?_).trans (keep (fun q h => all q (by simp [h])))
      intro j
      by_contra h
      have u := (lc.2 _ _).mp h
      rw [ca, all p (by simp)] at u
      omega
end LineReduction

/- Bruhat -/
open Matrix
namespace LineReduction
variable {m n : ℕ}

private theorem splice (L : Square m) (P : Matrix (Fin m) (Fin n) (ZMod 2)) (R : Square n)
    (r : Fin m) (c : Fin n) (x : Fin m → ZMod 2) (y : Fin n → ZMod 2)
    (hr : ∀ j, P r j = 0) (hc : ∀ i, P i c = 0)
    (hl : UnitLower L) (hp : PartialPerm P) (hu : UnitLower R)
    (hx : x r = 1) (hy : y c = 1)
    (hxx : ∀ i, i < r → x i = 0) (hyy : ∀ j, c < j → y j = 0) :
    ∃ (L' : Square m) (P' : Matrix (Fin m) (Fin n) (ZMod 2)) (R' : Square n),
    UnitLower L' ∧ PartialPerm P' ∧ UnitLower R' ∧
      (∀ i j, L' i r = x i ∧ R' c j = y j) ∧
      (∀ i j, (L' * P' * R') i j = (L * P * R) i j + x i * y j) ∧
      ∀ i j, P' i j ≠ 0 → P i j ≠ 0 ∨ (i = r ∧ j = c) := by
  let L' : Square m := Matrix.of fun i j => if j = r then x i else L i j
  let R' : Square n := Matrix.of fun i j => if i = c then y j else R i j
  let P' := P + Matrix.single r c 1
  have supp (i j) (h : P' i j ≠ 0) : P i j ≠ 0 ∨ (i = r ∧ j = c) := by
    by_contra! h'
    apply h
    simp [P', Matrix.single_apply, h'.1]
    exact fun u v => h'.2 u.symm v.symm
  refine ⟨L', P', R', ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, supp⟩
  · intro i
    by_cases h : i = r
    · subst i; simp [L', hx]
    · simp [L', h, hl.1]
  · intro i j h
    by_cases e : j = r
    · subst j; simp [L', hxx i h]
    · simp [L', e, hl.2 i j h]
  · intro i j k a b
    rcases supp i j a with u | ⟨rfl, rfl⟩
    · rcases supp i k b with v | ⟨rfl, rfl⟩
      · exact hp.1 i j k u v
      · exact (u (hr j)).elim
    · rcases supp _ k b with v | ⟨_, e⟩
      · exact (v (hr k)).elim
      · exact e.symm
  · intro i j k a b
    rcases supp j i a with u | ⟨rfl, rfl⟩
    · rcases supp k i b with v | ⟨rfl, rfl⟩
      · exact hp.2 i j k u v
      · exact (u (hc j)).elim
    · rcases supp k _ b with v | ⟨e, _⟩
      · exact (v (hc k)).elim
      · exact e.symm
  · intro i
    by_cases h : i = c
    · subst i; simp [R', hy]
    · simp [R', h, hu.1]
  · intro i j h
    by_cases e : i = c
    · subst i; simp [R', hyy j h]
    · simp [R', e, hu.2 i j h]
  · intro i j
    simp [L', R']
  · intro i j
    have left : L' * P = L * P := by
      ext a b
      rw [mul_apply, mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases e : k = r
      · subst k; simp [hr]
      · simp [L', e]
    have mid : L * P * R' = L * P * R := by
      ext a b
      rw [mul_apply, mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases e : k = c
      · subst k; simp [mul_apply, hc]
      · simp [R', e]
    rw [show P' = P + Matrix.single r c 1 from rfl, Matrix.mul_add, Matrix.add_mul, left, mid]
    rw [Matrix.add_apply]
    congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp [L', R']
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · intro k _ hk
      simp [mul_apply, Ne.symm hk]
    · simp

private theorem pivot (A : Matrix (Fin m) (Fin n) (ZMod 2)) (h : A ≠ 0) :
    ∃ r c, A r c = 1 ∧ (∀ i, i < r → ∀ j, A i j = 0) ∧ (∀ j, c < j → A r j = 0) := by
  classical
  let rows := Finset.univ.filter (fun i => ∃ j, A i j ≠ 0)
  have rowsNE : rows.Nonempty := by
    by_contra e
    apply h
    ext i j
    by_contra h'
    exact e ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, h'⟩⟩⟩
  let r := rows.min' rowsNE
  let cols := Finset.univ.filter (fun j => A r j ≠ 0)
  have colsNE : cols.Nonempty := by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (rows.min'_mem rowsNE)).2
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let c := cols.max' colsNE
  refine ⟨r, c, ?_, ?_, ?_⟩
  · have hne : A r c ≠ 0 := (Finset.mem_filter.mp (cols.max'_mem colsNE)).2
    revert hne
    generalize A r c = z
    revert z
    decide
  · intro i hi j
    by_contra hj
    exact (not_le.mpr hi) (rows.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj⟩⟩))
  · intro j hj
    by_contra e
    exact (not_le.mpr hj) (cols.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩))

private theorem factor_aux (k : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (bound : ∀ i j, A i j ≠ 0 → m ≤ i.val + k) :
    ∃ (L : Square m) (P : Matrix (Fin m) (Fin n) (ZMod 2)) (R : Square n),
      UnitLower L ∧ PartialPerm P ∧ UnitLower R ∧ A = L * P * R ∧
      ∀ i j, P i j ≠ 0 → (∃ a, A i a ≠ 0) ∧ (∃ b, A b j ≠ 0) := by
  induction k generalizing A with
  | zero =>
    have h : A = 0 := by
      ext i j
      by_contra e
      have := bound i j e
      omega
    subst A
    exact ⟨1, 0, 1, ⟨by simp, fun i j h => by simp [h.ne]⟩,
      ⟨by simp, by simp⟩, ⟨by simp, fun i j h => by simp [h.ne]⟩,
      by simp, by simp⟩
  | succ k ih =>
    by_cases h : A = 0
    · exact ih A (by simp [h])
    obtain ⟨r, c, hrc, above, beyond⟩ := pivot A h
    let B := A - Matrix.of fun i j => A i c * A r j
    have br (j) : B r j = 0 := by simp [B, hrc]
    have bc (i) : B i c = 0 := by simp [B, hrc]
    have row (i j) (hij : B i j ≠ 0) : ∃ a, A i a ≠ 0 := by
      by_contra! hz
      simp [B, hz] at hij
    have col (i j) (hij : B i j ≠ 0) : ∃ a, A a j ≠ 0 := by
      by_contra! hz
      simp [B, hz] at hij
    have next (i j) (hij : B i j ≠ 0) : m ≤ i.val + k := by
      have hi : r < i := by
        rcases lt_trichotomy i r with lt | eq | gt
        · exact (hij (by simp [B, above i lt])).elim
        · subst i; exact (hij (br j)).elim
        · exact gt
      have := bound r c (by simp [hrc])
      omega
    obtain ⟨L, P, R, hl, hp, hu, hb, supp⟩ := ih B next
    have hr (j) : P r j = 0 := by
      by_contra e
      obtain ⟨a, ha⟩ := (supp r j e).1
      exact ha (br a)
    have hc (i) : P i c = 0 := by
      by_contra e
      obtain ⟨a, ha⟩ := (supp i c e).2
      exact ha (bc a)
    obtain ⟨L', P', R', hl', hp', hu', _, eq, supp'⟩ :=
      splice L P R r c (fun i => A i c) (A r) hr hc hl hp hu hrc hrc
        (fun i hi => above i hi c) beyond
    refine ⟨L', P', R', hl', hp', hu', ?_, ?_⟩
    · ext i j
      rw [eq, ← hb]
      simp [B]
    · intro i j hij
      rcases supp' i j hij with old | ⟨rfl, rfl⟩
      · obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := supp i j old
        exact ⟨row i a ha, col b j hb'⟩
      · exact ⟨⟨j, by simp [hrc]⟩, ⟨i, by simp [hrc]⟩⟩

theorem bruhat (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ (L : Square m) (P : Matrix (Fin m) (Fin n) (ZMod 2)) (R : Square n),
      UnitLower L ∧ PartialPerm P ∧ UnitLower R ∧ A = L * P * R := by
  obtain ⟨L, P, R, hl, hp, hu, eq, _⟩ := factor_aux m A (by intros; omega)
  exact ⟨L, P, R, hl, hp, hu, eq⟩

end LineReduction

/- RowSort -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

theorem initial_labels {P : Rect n m} (hp : PartialPerm P) :
    ∃ a, Labels P a := by
  classical
  have row (i : Fin n) : ∃ z : ℕ, z ≤ m ∧ ∀ j : Fin m, P i j ≠ 0 ↔ z + j.val + 1 = m := by
    by_cases h : ∃ j, P i j ≠ 0
    · obtain ⟨k, hk⟩ := h
      refine ⟨m - 1 - k.val, by omega, fun j => ⟨fun hj => ?_, fun e => ?_⟩⟩
      · have := hp.1 i j k hj hk
        omega
      · have : j = k := by omega
        rwa [this]
    · push Not at h
      exact ⟨m, le_rfl, fun j => by rw [h]; simp; omega⟩
  choose a ha hb using row
  exact ⟨a, ha, hb⟩

def runRows (g : ℕ → Matching n) (A : Rect n m) : ℕ → Rect n m
  | 0 => A
  | k+1 => layerX (g k) * runRows g A k

def SortedPivots (P : Rect n m) : Prop :=
  ∀ i j, P i j ≠ 0 → ∀ r, r < i → ∃ s, P r s ≠ 0 ∧ j < s

theorem sort_factored (A : Rect n m) (L : Square n) (P : Rect n m) (R : Square m)
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (eq : A = L * P * R) :
    ∃ (g : ℕ → Matching n) (M : Square n) (Q : Rect n m) (N : Square m),
      (∀ t, Legal (g t)) ∧ UnitLower M ∧ PartialPerm Q ∧ UnitLower N ∧
      SortedPivots Q ∧ runRows g A n = M * Q * N ∧
      (∀ j, (∃ i, Q i j ≠ 0) ↔ ∃ i, P i j ≠ 0) := by
  obtain ⟨a, lab⟩ := initial_labels hp
  obtain ⟨states, layers, startLayer, sorted, moves⟩ := strict_sort_labels a
  let g := fun t => flipGates (layers t)
  have aux (k : ℕ) : ∃ (M : Square n) (Q : Rect n m) (N : Square m),
      UnitLower M ∧ PartialPerm Q ∧ UnitLower N ∧ Labels Q (states k) ∧
      runRows g A k = M * Q * N ∧ (∀ j, (∃ i, Q i j ≠ 0) ↔ ∃ i, P i j ≠ 0) := by
    induction k with
    | zero => exact ⟨L, P, R, hl, hp, hr, by rwa [startLayer], eq, fun _ => Iff.rfl⟩
    | succ k ih =>
      obtain ⟨M,Q,N,hm,hq,hn,hc,e,col⟩ := ih
      obtain ⟨M',Q',N',hm',hq',hn',hc',e',col',_⟩ :=
        parallel_pivot _ _ _ (moves k).1 (moves k).2 M Q N hm hq hn hc
      exact ⟨M',Q',N',hm',hq',hn',hc', by rw [runRows, e]; exact e', fun j => (col' j).trans (col j)⟩
  obtain ⟨M,Q,N,hm,hq,hn,hc,e,col⟩ := aux n
  refine ⟨g,M,Q,N,fun t => reverse_legal (moves t).1.1,hm,hq,hn,?_,e,col⟩
  intro i j hij r ri
  have x := (hc.2 i j).mp hij
  have y := sorted ri.le
  let s : Fin m := ⟨m - 1 - states n r, by omega⟩
  have z : Q r s ≠ 0 := (hc.2 _ _).mpr (by change states n r + (m - 1 - states n r) + 1 = m; omega)
  refine ⟨s,z,?_⟩
  have ne : r ≠ i := ri.ne
  have ns : s ≠ j := by
    intro h
    rw [← h] at hij
    exact ne (hq.2 s r i z hij)
  have se : s.val = m - 1 - states n r := rfl
  omega
end LineReduction

/- ReverseTranspose -/
open Matrix
namespace LineReduction
variable {n m k : ℕ}

def reverseTranspose (A : Rect n m) : Rect m n := Aᵀ.submatrix Fin.rev Fin.rev

@[simp] theorem reverseTranspose_apply (A : Rect n m) (i : Fin m) (j : Fin n) :
    reverseTranspose A i j = A j.rev i.rev := rfl

@[simp] theorem reverseTranspose_twice (A : Rect n m) :
    reverseTranspose (reverseTranspose A) = A := by
  ext i j
  simp

@[simp] theorem reverseTranspose_one (n : ℕ) : reverseTranspose (1 : Square n) = 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.rev_injective.eq_iff, eq_comm]

theorem reverseTranspose_mul (A : Rect n m) (B : Rect m k) :
    reverseTranspose (A * B) = reverseTranspose B * reverseTranspose A := by
  unfold reverseTranspose
  rw [transpose_mul]
  exact (submatrix_mul_equiv Bᵀ Aᵀ Fin.rev Fin.revPerm Fin.rev).symm

theorem UnitLower.revT {A : Square n} (h : UnitLower A) : UnitLower (reverseTranspose A) :=
  ⟨fun i => h.1 i.rev, fun i j hij => h.2 j.rev i.rev (Fin.rev_lt_rev.mpr hij)⟩

theorem PartialPerm.revT {P : Rect n m} (h : PartialPerm P) : PartialPerm (reverseTranspose P) :=
  ⟨fun i j k hj hk => Fin.rev_injective (h.2 i.rev j.rev k.rev hj hk),
   fun i j k hj hk => Fin.rev_injective (h.1 i.rev j.rev k.rev hj hk)⟩

theorem reverseTranspose_xorGate (c t : Fin n) :
    reverseTranspose (xorGate c t) = xorGate t.rev c.rev := by
  ext i j
  have e (a b : Fin n) : a = b.rev ↔ a.rev = b := by
    rw [← Fin.rev_injective.eq_iff (a := a) (b := b.rev), Fin.rev_rev]
  have o := congrFun (congrFun (reverseTranspose_one n) i) j
  change (1 : Square n) j.rev i.rev = (1 : Square n) i j at o
  simp only [reverseTranspose_apply, xorGate, Matrix.add_apply, o, Matrix.single_apply, e, and_comm]

def reverseGate (g : Fin n × Fin n) : Fin n × Fin n := (g.2.rev, g.1.rev)

def reverseMatching (g : Matching n) : Matching n := (g.map reverseGate).reverse

theorem reverseTranspose_layerX (g : Matching n) :
    reverseTranspose (layerX g) = layerX (reverseMatching g) := by
  induction g with
  | nil => simp [layerX, reverseMatching]
  | cons p t ih =>
    change reverseTranspose (xorGate p.1 p.2 * layerX t) = _
    rw [reverseTranspose_mul, reverseTranspose_xorGate, ih]
    simp [reverseMatching, layerX, reverseGate]

theorem Legal.reverseMatching {g : Matching n} (h : Legal g) :
    Legal (LineReduction.reverseMatching g) := by
  unfold LineReduction.reverseMatching
  constructor
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hq)
    have e := h.1 p hp
    simp only [lineAdjacent, reverseGate, Fin.val_rev] at *
    omega
  · rw [List.pairwise_reverse]
    refine List.Pairwise.map _ ?_ h.2
    · intro a b hab
      unfold lineDisjoint reverseGate
      simp only [ne_eq, Fin.rev_injective.eq_iff]
      exact ⟨hab.2.2.2.symm, hab.2.1.symm, hab.2.2.1.symm, hab.1.symm⟩
end LineReduction

/- BothSides -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

def runCols (g : ℕ → Matching m) (A : Rect n m) : ℕ → Rect n m
  | 0 => A
  | k+1 => runCols g A k * layerX (g k)

theorem cols_rev (g : ℕ → Matching m) (A : Rect n m) (k : ℕ) :
    runCols (fun t => reverseMatching (g t)) A k =
      reverseTranspose (runRows g (reverseTranspose A) k) := by
  induction k with
  | zero => simp [runCols, runRows]
  | succ k ih =>
    rw [runCols, ih, runRows, reverseTranspose_mul, reverseTranspose_layerX]

def Packed (P : Rect n m) : Prop :=
  SortedPivots P ∧ ∀ i j, P i j ≠ 0 → ∀ t, j < t → ∃ r, P r t ≠ 0

theorem both_sides (A : Rect n m) :
    ∃ (g : ℕ → Matching n) (h : ℕ → Matching m)
      (L : Square n) (P : Rect n m) (R : Square m),
      (∀ t, Legal (g t)) ∧ (∀ t, Legal (h t)) ∧
      UnitLower L ∧ PartialPerm P ∧ UnitLower R ∧ Packed P ∧
      runRows g (runCols h A m) n = L * P * R := by
  obtain ⟨L,P,R,hl,hp,hr,e⟩ := bruhat (reverseTranspose A)
  obtain ⟨h,M,Q,N,hh,hm,hq,hn,sort,eq,_⟩ :=
    sort_factored _ L P R hl hp hr e
  let h' := fun t => reverseMatching (h t)
  have form : runCols h' A m = reverseTranspose N * reverseTranspose Q * reverseTranspose M := by
    unfold h'
    rw [cols_rev, eq, reverseTranspose_mul, reverseTranspose_mul, Matrix.mul_assoc]
  obtain ⟨g,D,B,E,hg,hd,hb,he,order,done,cols⟩ :=
    sort_factored _ _ _ _ hn.revT hq.revT hm.revT form
  refine ⟨g,h',D,B,E,hg,fun t => (hh t).reverseMatching,hd,hb,he,⟨order,?_⟩,done⟩
  intro i j hij t jt
  apply (cols t).mpr
  obtain ⟨v,hv⟩ := (cols j).mp ⟨i,hij⟩
  have lt : t.rev < j.rev := by simp [jt]
  obtain ⟨w,hw,_⟩ := sort j.rev v.rev hv t.rev lt
  exact ⟨w.rev, by simpa using hw⟩
end LineReduction

/- AntiDiagonal -/
open Matrix
namespace LineReduction
variable {n m : ℕ} {P : Rect n m}

theorem pivot_anti (hp : PartialPerm P) (h : Packed P)
    (i : Fin n) (j : Fin m) (nz : P i j ≠ 0) :
    i.val + j.val + 1 = m := by
  cases n
  · exact Fin.elim0 i
  rename_i n
  induction i using Fin.induction generalizing j with
  | zero =>
    by_contra bad
    simp only [Fin.val_zero, zero_add] at bad
    let t : Fin m := ⟨j.val + 1, by omega⟩
    have jt : j < t := by exact Fin.lt_def.mpr (Nat.lt_succ_self _)
    obtain ⟨r,hr⟩ := h.2 _ _ nz t jt
    by_cases e : r = 0
    · subst r
      exact jt.ne (hp.1 _ _ _ nz hr)
    have lt : (0 : Fin (n + 1)) < r := Fin.pos_of_ne_zero e
    obtain ⟨s,hs,ts⟩ := h.1 _ _ hr 0 lt
    exact (jt.trans ts).ne (hp.1 _ _ _ nz hs)
  | succ i ih =>
    have lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
    obtain ⟨s,hs,js⟩ := h.1 _ _ nz i.castSucc lt
    have eq := ih s hs
    let t : Fin m := ⟨j.val + 1, by omega⟩
    have jt : j < t := Fin.lt_def.mpr (Nat.lt_succ_self _)
    obtain ⟨r,hr⟩ := h.2 _ _ nz t jt
    have ri : r < i.succ := by
      rcases lt_trichotomy r i.succ with l | e | g
      · exact l
      · subst r
        exact (jt.ne (hp.1 _ _ _ nz hr)).elim
      · obtain ⟨q,hq,tq⟩ := h.1 _ _ hr i.succ g
        exact ((jt.trans tq).ne (hp.1 _ _ _ nz hq)).elim
    have st : s ≤ t := by
      rcases lt_or_eq_of_le (show r ≤ i.castSucc by exact Nat.le_of_lt_succ ri) with l | e
      · obtain ⟨q,hq,sq⟩ := h.1 _ _ hs r l
        rw [hp.1 _ _ _ hr hq]
        exact sq.le
      · subst r
        exact (hp.1 _ _ _ hs hr).le
    have et : t.val = j.val + 1 := rfl
    rw [Fin.val_castSucc] at eq
    rw [Fin.val_succ]
    omega

theorem anti_value (hp : PartialPerm P) (h : Packed P)
    (i : Fin n) (j : Fin m) :
    P i j = if (∃ k, P i k ≠ 0) ∧ i.val + j.val + 1 = m then 1 else 0 := by
  split
  · next hz =>
      obtain ⟨⟨k,hk⟩,eq⟩ := hz
      have q := pivot_anti hp h i k hk
      have e : j = k := by omega
      rw [e]
      have bit : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
      exact bit _ hk
  · next hz =>
      by_contra bad
      exact hz ⟨⟨j,bad⟩,pivot_anti hp h i j bad⟩
end LineReduction

/- ParallelDepth -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

def runBoth (g : ℕ → Matching n) (h : ℕ → Matching m) (A : Rect n m) :
    ℕ → Rect n m
  | 0 => A
  | t+1 => layerX (g t) * runBoth g h A t * layerX (h t)

theorem row_post (g : ℕ → Matching n) (A : Rect n m) (B : Square m) (k : ℕ) :
    runRows g (A * B) k = runRows g A k * B := by
  induction k with
  | zero => rfl
  | succ k ih => rw [runRows, ih, runRows, Matrix.mul_assoc]

theorem run_parallel (g : ℕ → Matching n) (h : ℕ → Matching m) (A : Rect n m) (k : ℕ) :
    runBoth g h A k = runRows g (runCols h A k) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [runBoth, ih, runCols, runRows, row_post, Matrix.mul_assoc]

def padLayers (g : ℕ → Matching n) (k : ℕ) : Matching n := if k < n then g k else []

theorem pad_legal {g : ℕ → Matching n} (hg : ∀ k, Legal (g k)) (k : ℕ) :
    Legal (padLayers g k) := by
  unfold padLayers
  split
  · exact hg k
  · simp [Legal]

theorem row_pad (g : ℕ → Matching n) (A : Rect n m) (k : ℕ) :
    runRows (padLayers g) A k = runRows g A (min k n) := by
  induction k with
  | zero => simp [runRows]
  | succ k ih =>
    rw [runRows, ih]
    by_cases h : k < n
    · rw [min_eq_left h.le, min_eq_left h, runRows, padLayers, ite_eq_left h]
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp [padLayers, h, layerX]

theorem col_pad (g : ℕ → Matching m) (A : Rect n m) (k : ℕ) :
    runCols (padLayers g) A k = runCols g A (min k m) := by
  induction k with
  | zero => simp [runCols]
  | succ k ih =>
    rw [runCols, ih]
    by_cases h : k < m
    · rw [min_eq_left h.le, min_eq_left h, runCols, padLayers, ite_eq_left h]
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp [padLayers, h, layerX]

theorem residual_depth (A : Rect n m) :
    ∃ (g : ℕ → Matching n) (h : ℕ → Matching m)
      (L : Square n) (P : Rect n m) (R : Square m),
      (∀ t, Legal (g t)) ∧ (∀ t, Legal (h t)) ∧ UnitLower L ∧ PartialPerm P ∧
      UnitLower R ∧ Packed P ∧ (∀ i j, P i j ≠ 0 → i.val + j.val + 1 = m) ∧
      runBoth g h A (max n m) = L * P * R := by
  obtain ⟨g,h,L,P,R,hg,hh,hl,hp,hr,pack,e⟩ := both_sides A
  refine ⟨padLayers g, padLayers h,L,P,R,pad_legal hg,pad_legal hh,hl,hp,hr,pack,
    pivot_anti hp pack,?_⟩
  rw [run_parallel, row_pad, col_pad, min_eq_right (le_max_left n m),
    min_eq_right (le_max_right n m), e]
end LineReduction

/- Bridge -/
open Matrix
namespace LineReduction
variable {n m N : ℕ}

def liftPair (f : Fin n → Fin N) (p : Fin n × Fin n) := (f p.1, f p.2)

def joinLayer (g : Matching n) (h : Matching m) : Matching (n+m) :=
  (flipGates g).map (liftPair (Fin.castAdd m)) ++ h.map (liftPair (Fin.natAdd n))

theorem lift_legal (f : Fin n → Fin N) (shift : ℕ)
    (e : ∀ i, (f i).val = shift + i.val) {g : Matching n} (hg : Legal g) :
    Legal (g.map (liftPair f)) := by
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have a := hg.1 q hq
    unfold lineAdjacent at a ⊢
    simp only [liftPair, e]
    omega
  · have inj : Function.Injective f := by
      intro i j eq
      have h := congrArg Fin.val eq
      rw [e, e] at h
      omega
    apply List.pairwise_map.mpr
    exact hg.2.imp fun {_ _} h => ⟨inj.ne h.1, inj.ne h.2.1, inj.ne h.2.2.1, inj.ne h.2.2.2⟩

theorem join_legal {g : Matching n} {h : Matching m} (hg : Legal g) (hh : Legal h) :
    Legal (joinLayer g h) := by
  have l := lift_legal (Fin.castAdd m) 0 (by intro i; simp) (reverse_legal hg)
  have r := lift_legal (Fin.natAdd n) n (by intro i; simp) hh
  refine ⟨?_, List.pairwise_append.mpr ⟨l.2, r.2, ?_⟩⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (l.1 p) (r.1 p)
  · intro p hp q hq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
    have apart (i : Fin n) (j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd n j := by
      intro e; have z := congrArg Fin.val e; simp at z; omega
    exact ⟨apart _ _, apart _ _, apart _ _, apart _ _⟩

theorem flip_transpose (g : Matching n) (hg : Legal g) :
    layerX (flipGates g) = (layerX g)ᵀ := by
  induction g with
  | nil => simp [layerX, flipGates]
  | cons p g ih =>
    obtain ⟨hs, hd⟩ := List.pairwise_cons.mp hg.2
    have eq := ih ⟨fun q h => hg.1 q (by simp [h]), hd⟩
    have tr : (xorGate p.1 p.2)ᵀ = xorGate p.2 p.1 := by simp [xorGate]
    have c := xorGate_layer_comm p g hs
    change xorGate p.2 p.1 * layerX (flipGates g) = (xorGate p.1 p.2 * layerX g)ᵀ
    rw [eq, c, transpose_mul, tr]

def selectWire (f : Fin n → Fin N) : Rect N n :=
  of fun i j => if i = f j then 1 else 0

theorem select_gate (f : Fin n → Fin N) (hf : Function.Injective f) (a b : Fin n) :
    xorGate (f a) (f b) * selectWire f = selectWire f * xorGate a b := by
  rw [xorGate, xorGate, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext i j
  by_cases e : i = f b <;> by_cases d : j = a
  · subst i j
    rw [single_mul_apply_same, mul_single_apply_same]
    simp [selectWire]
  · subst i
    rw [single_mul_apply_same, mul_single_apply_of_ne _ _ _ _ _ d]
    simp [selectWire, hf.eq_iff, Ne.symm d]
  · subst j
    rw [single_mul_apply_of_ne _ _ _ _ _ e, mul_single_apply_same]
    simp [selectWire, e]
  · rw [single_mul_apply_of_ne _ _ _ _ _ e, mul_single_apply_of_ne _ _ _ _ _ d]

theorem select_layer (f : Fin n → Fin N) (hf : Function.Injective f) (g : Matching n) :
    layerX (g.map (liftPair f)) * selectWire f = selectWire f * layerX g := by
  induction g with
  | nil => simp [layerX]
  | cons p g ih =>
    simp only [layerX, List.map_cons, List.prod_cons, liftPair] at ih ⊢
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, select_gate f hf, Matrix.mul_assoc]

theorem select_away (f : Fin n → Fin N) (k : Fin m → Fin N)
    (apart : ∀ i j, f i ≠ k j) (g : Matching n) :
    layerX (g.map (liftPair f)) * selectWire k = selectWire k := by
  induction g with
  | nil => simp [layerX]
  | cons p g ih =>
    simp only [layerX, List.map_cons, List.prod_cons, liftPair] at ih ⊢
    rw [Matrix.mul_assoc, ih, xorGate, Matrix.add_mul, Matrix.one_mul]
    ext i j
    rw [Matrix.add_apply]
    by_cases h : i = f p.2
    · subst i
      rw [single_mul_apply_same]
      simp [selectWire, apart]
    rw [single_mul_apply_of_ne _ _ _ _ _ h, add_zero]
end LineReduction

/- StairRecursive -/
open Matrix
namespace LineReduction
variable {n N d : ℕ}

/-- Extend a graph matrix by zero on the unused wires. -/
def spread (f : Fin n → Fin N) (A : Square n) : Square N :=
  selectWire f * A * (selectWire f)ᵀ

theorem spread_entry (f : Fin n → Fin N) (hf : Function.Injective f)
    (A : Square n) (i j : Fin n) : spread f A (f i) (f j) = A i j := by
  simp [spread, Matrix.mul_apply, selectWire, hf.eq_iff]

theorem spread_zero (f : Fin n → Fin N) (A : Square n) (i j : Fin N)
    (hi : ∀ a, i ≠ f a) : spread f A i j = 0 := by
  simp [spread, Matrix.mul_apply, selectWire, hi]

theorem spread_symm (f : Fin n → Fin N) (A : Square n) (ha : Aᵀ = A) :
    (spread f A)ᵀ = spread f A := by
  simp [spread, transpose_mul, ha, Matrix.mul_assoc]

theorem spread_single (f : Fin n → Fin N) (i j : Fin n) (v : ZMod 2) :
    spread f (single i j v) = single (f i) (f j) v := by
  ext p q
  rw [spread, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [mul_single_apply_same]
    by_cases hi : p = f i <;> by_cases hj : q = f j <;>
      simp [selectWire, hi, hj, Eq.comm]
  · intro k _ ne
    rw [mul_single_apply_of_ne _ _ _ _ _ ne _, zero_mul]
  · simp

theorem spread_add (f : Fin n → Fin N) (A B : Square n) :
    spread f (A + B) = spread f A + spread f B := by
  simp [spread, Matrix.mul_add, Matrix.add_mul]

theorem spread_edges (f : Fin n → Fin N) (g : Matching n) :
    spread f (edges g) = edges (g.map (liftPair f)) := by
  induction g with
  | nil => simp [edges, spread]
  | cons p g ih =>
    change spread f (edge p.1 p.2 + edges g) = _
    rw [spread_add, ih]
    simp [edge, spread_add, spread_single, edges, liftPair]

theorem spread_layer (f : Fin n → Fin N) (hf : Function.Injective f) (A : Square n)
    (g : Matching n) (hg : Legal g) (lifted : Legal (g.map (liftPair f))) :
    spread f ((layerX g)ᵀ * A * layerX g) =
      (layerX (g.map (liftPair f)))ᵀ * spread f A * layerX (g.map (liftPair f)) := by
  have e : (layerX (g.map (liftPair f)))ᵀ * selectWire f = selectWire f * (layerX g)ᵀ := by
    rw [← flip_transpose _ lifted, ← flip_transpose _ hg]
    have flip : flipGates (g.map (liftPair f)) = (flipGates g).map (liftPair f) := by
      simp [flipGates, List.map_map]
      intros; rfl
    rw [flip, select_layer f hf]
  have right := congrArg Matrix.transpose e
  rw [transpose_mul, transpose_transpose, transpose_mul, transpose_transpose] at right
  unfold spread
  simp only [Matrix.mul_assoc]
  rw [right]
  simp only [← Matrix.mul_assoc]
  rw [e]

theorem Schedule.spread {A : Square n} (sched : Schedule A d)
    (f : Fin n → Fin N) (offset : ℕ) (hf : ∀ i, (f i).val = offset + i.val) :
    Schedule (LineReduction.spread f A) d := by
  have inj : Function.Injective f := by
    intro i j e
    have u := congrArg Fin.val e
    rw [hf, hf] at u
    omega
  induction sched with
  | start => simpa [LineReduction.spread] using (Schedule.start (n := N))
  | phase _ g legal ih =>
    rw [spread_add, spread_edges]
    exact ih.phase _ (lift_legal f offset hf legal)
  | xor _ g legal ih =>
    have ok := lift_legal f offset hf legal
    rw [spread_layer f inj _ g legal ok]
    exact ih.xor _ ok
  | diag _ D hd hz ih =>
    rw [spread_add]
    apply ih.diag _ (spread_symm f D hd)
    intro i j ne
    by_cases h : ∃ a, i = f a
    · obtain ⟨a,rfl⟩ := h
      by_cases e : ∃ b, j = f b
      · obtain ⟨b,rfl⟩ := e
        rw [spread_entry f inj, hz a b (by intro eq; exact ne (congrArg f eq))]
      · push Not at e
        rw [← transpose_apply (LineReduction.spread f D) j (f a), spread_symm f D hd]
        exact spread_zero _ _ _ _ e
    · push Not at h
      exact spread_zero _ _ _ _ h

/-- The first n wires are exactly the image of two successive castSucc inclusions. -/
def upTwo (i : Fin n) : Fin (n+2) := i.castSucc.castSucc

theorem upTwo_val (i : Fin n) : (upTwo i).val = i.val := rfl

theorem upTwo_inj : Function.Injective (@upTwo n) := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin (n+2) => k.val) h)

theorem restore_pair {D : Square (n+2)} (sym : Dᵀ = D)
    (z : ∀ i j : Fin (n+2), n ≤ i.val → i ≠ j → D i j = 0)
    (small : Schedule (D.submatrix upTwo upTwo) d) : Schedule D d := by
  let B := spread upTwo (D.submatrix upTwo upTwo)
  have bs : Bᵀ = B := spread_symm _ _ (by
    rw [transpose_submatrix, sym])
  have agree (i j : Fin (n+2)) (ne : i ≠ j) : B i j = D i j := by
    have tail (u v : Fin (n+2)) (hu : n ≤ u.val) (neq : u ≠ v) : B u v = D u v := by
      rw [z u v hu neq]
      apply spread_zero
      intro a
      have e := upTwo_val a
      omega
    by_cases h : n ≤ i.val
    · exact tail i j h ne
    by_cases h' : n ≤ j.val
    · rw [← transpose_apply B j i, bs, ← transpose_apply D j i, sym]
      exact tail j i h' ne.symm
    let a : Fin n := ⟨i.val, by omega⟩
    let b : Fin n := ⟨j.val, by omega⟩
    have ia : i = upTwo a := Fin.ext rfl
    have jb : j = upTwo b := Fin.ext rfl
    rw [ia, jb]
    exact spread_entry _ upTwo_inj _ a b
  have hB : Schedule B d := small.spread upTwo 0 (by intro i; simp [upTwo])
  have h := hB.diag (D - B) (by rw [transpose_sub, sym, bs]) (by
    intro i j ne
    rw [Matrix.sub_apply, agree i j ne, sub_self])
  rwa [sub_add_cancel] at h

theorem sequential_depth (n : ℕ) (S : Square n) (sym : Sᵀ = S) :
    ∃ d, 2*d ≤ n*(n-1) ∧ Schedule S d := by
  match n with
  | 0 | 1 =>
    refine ⟨0, by omega, ?_⟩
    have s := Schedule.start.diag S sym (fun i j ne => (ne (Subsingleton.elim i j)).elim)
    rwa [add_zero] at s
  | n+2 =>
    obtain ⟨D,c,hc,hd,hz,back⟩ := staircase_elimination S sym (by omega)
    have sm : (D.submatrix upTwo upTwo)ᵀ = D.submatrix upTwo upTwo := by
      rw [transpose_submatrix, hd]
    obtain ⟨d,hdepth,sch⟩ := sequential_depth n _ sm
    have full := restore_pair hd (by simpa using hz) sch
    refine ⟨d+c,?_,back d full⟩
    have e : (n+2)*(n+2-1) = n*(n-1) + 2*(2*n+1) := by
      cases n with
      | zero => rfl
      | succ n => simp only [Nat.succ_sub_one]; ring
    rw [e]
    omega
termination_by n

theorem staircase_bound (n : ℕ) (S : Square n) (sym : Sᵀ = S) :
    ∃ d, d ≤ n*(n-1)/2 ∧ Schedule S d := by
  obtain ⟨d,h,e⟩ := sequential_depth n S sym
  exact ⟨d,by omega,e⟩
end LineReduction

/- LiftTrace -/
open Matrix
namespace LineReduction
variable {n m N : ℕ}

def BoxOp.lift (f : Fin n → Fin N) : BoxOp n → BoxOp N
  | .gate g => .gate ⟨g.slot, liftPair f g.wire, g.xor⟩
  | .diag t i x => .diag t (f i) x

@[simp] theorem BoxOp.lift_time (f : Fin n → Fin N) (a : BoxOp n) :
    (a.lift f).time = a.time := by cases a <;> rfl

@[simp] theorem BoxOp.lift_support (f : Fin n → Fin N) (a : BoxOp n) :
    (a.lift f).support = liftPair f a.support := by cases a <;> rfl

def BoxOp.adjacent (a : BoxOp n) : Prop :=
  match a with
  | .gate g => lineAdjacent g.wire.1 g.wire.2
  | .diag _ _ _ => True

theorem BoxOp.adjacent_lift (f : Fin n → Fin N) (offset : ℕ)
    (hf : ∀ i, (f i).val = offset+i.val) {a : BoxOp n} (h : a.adjacent) :
    (a.lift f).adjacent := by
  cases a with
  | diag => trivial
  | gate p =>
    change lineAdjacent p.wire.1 p.wire.2 at h
    change lineAdjacent (f p.wire.1) (f p.wire.2)
    unfold lineAdjacent at h ⊢
    simp only [hf]
    omega

theorem BoxOp.disjoint_lift (f : Fin n → Fin N) (hf : Function.Injective f)
    {a b : BoxOp n} (h : lineDisjoint a.support b.support) :
    lineDisjoint (a.lift f).support (b.lift f).support := by
  rw [lift_support,lift_support]
  exact ⟨fun e => h.1 (hf e),fun e => h.2.1 (hf e),
    fun e => h.2.2.1 (hf e),fun e => h.2.2.2 (hf e)⟩

theorem BoxOp.disjoint_lift_apart (f : Fin n → Fin N) (g : Fin m → Fin N)
    (apart : ∀ i j, f i ≠ g j) (a : BoxOp n) (b : BoxOp m) :
    lineDisjoint (a.lift f).support (b.lift g).support := by
  rw [lift_support,lift_support]
  exact ⟨apart _ _,apart _ _,apart _ _,apart _ _⟩

theorem spread_layer_other (f : Fin n → Fin N) (g : Fin m → Fin N)
    (apart : ∀ i j, f i ≠ g j)
    (B : Square m) (l : Matching n) (legal : Legal (l.map (liftPair f))) :
    (layerX (l.map (liftPair f)))ᵀ * spread g B * layerX (l.map (liftPair f)) =
      spread g B := by
  have left : (layerX (l.map (liftPair f)))ᵀ * selectWire g = selectWire g := by
    rw [← flip_transpose _ legal]
    have flip : flipGates (l.map (liftPair f)) = (flipGates l).map (liftPair f) := by
      simp [flipGates,List.map_map]
      intros; rfl
    rw [flip,select_away f g apart]
  have right := congrArg Matrix.transpose left
  rw [transpose_mul,transpose_transpose] at right
  unfold spread
  calc
    _ = ((layerX (l.map (liftPair f)))ᵀ * selectWire g) * B *
        ((selectWire g)ᵀ * layerX (l.map (liftPair f))) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [left,right]

theorem lift_action_spread (f : Fin n → Fin N) (g : Fin m → Fin N) (offset : ℕ)
    (hf : ∀ i, (f i).val = offset+i.val) (apart : ∀ i j, f i ≠ g j)
    (a : BoxOp n) (adj : a.adjacent) (A : Square n) (B : Square m) :
    (a.lift f).action (spread f A + spread g B) = spread f (a.action A) + spread g B := by
  cases a with
  | diag t i x =>
    change single (f i) (f i) x + (spread f A + spread g B) =
      spread f (single i i x + A) + spread g B
    rw [spread_add,spread_single,add_assoc]
  | gate p =>
    cases h : p.xor
    · simp only [BoxOp.lift,BoxOp.action,TimedGate.action,h,Bool.false_eq_true,ite_false,
        layerAction,layerX,List.map_nil,List.prod_nil,transpose_one,Matrix.one_mul,Matrix.mul_one]
      rw [spread_add, ← add_assoc]
      congr 1
      rw [spread_edges]
      rfl
    · have injective : Function.Injective f := by
        intro i j eq
        have val := congrArg Fin.val eq
        rw [hf,hf] at val
        exact Fin.ext (Nat.add_left_cancel val)
      let l : Matching n := [p.wire]
      have legal : Legal l := by simpa [Legal,l,BoxOp.adjacent] using adj
      have lifted := lift_legal f offset hf legal
      have e := spread_layer f injective A l legal lifted
      have e' := spread_layer_other f g apart B l lifted
      change _ = _
      simp only [BoxOp.lift,BoxOp.action,TimedGate.action,h,ite_true,layerAction,
        edges,List.map_nil,List.sum_nil,zero_add]
      change (layerX (l.map (liftPair f)))ᵀ * (spread f A + spread g B) *
        layerX (l.map (liftPair f)) =
        spread f ((layerX l)ᵀ * A * layerX l) + spread g B
      rw [Matrix.mul_add,Matrix.add_mul,e,e']

theorem execute_lift_spread (f : Fin n → Fin N) (g : Fin m → Fin N) (offset : ℕ)
    (hf : ∀ i, (f i).val = offset+i.val) (apart : ∀ i j, f i ≠ g j)
    (ops : List (BoxOp n)) (A : Square n) (B : Square m)
    (adj : ∀ a ∈ ops, BoxOp.adjacent a) :
    execute BoxOp.action (ops.map (BoxOp.lift f)) (spread f A + spread g B) =
      spread f (execute BoxOp.action ops A) + spread g B := by
  induction ops with
  | nil => rfl
  | cons a as ih =>
    change (a.lift f).action
      (execute BoxOp.action (as.map (BoxOp.lift f)) (spread f A + spread g B)) =
      spread f (a.action (execute BoxOp.action as A)) + spread g B
    rw [ih (fun b hb => adj b (List.mem_cons_of_mem _ hb))]
    exact lift_action_spread f g offset hf apart a (adj a (by simp)) _ B

def TraceBox.liftOps (f : Fin n → Fin N) (u : TraceBox n) : List (BoxOp N) :=
  u.ops.map (BoxOp.lift f)

theorem TraceBox.adjacent_ops (u : TraceBox n) (h : lineAdjacent u.a u.b)
    (a : BoxOp n) (ha : a ∈ u.ops) : a.adjacent := by
  cases a with
  | gate p => exact (u.gates h p ha).1
  | diag => trivial

theorem TraceBox.liftOps_action (f : Fin n → Fin N) (g : Fin m → Fin N) (offset : ℕ)
    (hf : ∀ i, (f i).val = offset+i.val) (apart : ∀ i j, f i ≠ g j)
    (u : TraceBox n) (adj : lineAdjacent u.a u.b) (A : Square n) (B : Square m) :
    execute BoxOp.action (u.liftOps f) (spread f A + spread g B) =
      spread f (execute BoxOp.action u.ops A) + spread g B :=
  execute_lift_spread f g offset hf apart u.ops A B (u.adjacent_ops adj)

theorem execute_lift_trace (f : Fin n → Fin N) (g : Fin m → Fin N) (offset : ℕ)
    (hf : ∀ i, (f i).val = offset+i.val) (apart : ∀ i j, f i ≠ g j)
    (bs : List (TraceBox n)) (A : Square n) (B : Square m)
    (adj : ∀ u ∈ bs, lineAdjacent u.a u.b) :
    execute BoxOp.action (bs.flatMap (TraceBox.liftOps f)) (spread f A + spread g B) =
      spread f (execute BoxOp.action (bs.flatMap TraceBox.ops) A) + spread g B := by
  have eq : bs.flatMap (TraceBox.liftOps f) =
      (bs.flatMap TraceBox.ops).map (BoxOp.lift f) := by
    clear adj
    induction bs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append]
      exact congrArg (fun ys => x.liftOps f ++ ys) ih
  rw [eq]
  refine execute_lift_spread f g offset hf apart _ A B ?_
  intro a ha
  obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp ha
  exact u.adjacent_ops (adj u hu) a ha

end LineReduction

/- AffineTrace -/
open Matrix
namespace LineReduction
variable {n : ℕ}

def linearOp : BoxOp n → Square n → Square n
  | .gate g =>
    if g.xor then fun S => (layerX [g.wire])ᵀ * S * layerX [g.wire] else id
  | .diag _ _ _ => id

theorem linearOp_add (a : BoxOp n) (S T : Square n) :
    linearOp a (S+T) = linearOp a S + linearOp a T := by
  cases a with
  | diag => rfl
  | gate g =>
    simp only [linearOp]
    split
    · simp only [Matrix.mul_add, Matrix.add_mul]
    · rfl

theorem action_add (a : BoxOp n) (S T : Square n) :
    a.action (S+T) = a.action S + linearOp a T := by
  cases a with
  | diag => simp [BoxOp.action,linearOp,add_assoc]
  | gate g =>
    simp only [BoxOp.action,TimedGate.action,linearOp]
    split
    · simp [layerAction,edges,Matrix.mul_add,Matrix.add_mul]
    · simp [layerAction,layerX,add_assoc]

theorem execute_affine (ops : List (BoxOp n)) (S T : Square n) :
    execute BoxOp.action ops (S+T) =
      execute BoxOp.action ops S + execute linearOp ops T := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    change a.action (execute BoxOp.action ops (S+T)) = _
    rw [ih, action_add]
    rfl

theorem linear_execute_add (ops : List (BoxOp n)) (S T : Square n) :
    execute linearOp ops (S+T) = execute linearOp ops S + execute linearOp ops T := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    change linearOp a (execute linearOp ops (S+T)) = _
    rw [ih,linearOp_add]
    rfl

theorem linearOp_zero (a : BoxOp n) : linearOp a 0 = 0 := by
  cases a with
  | diag => rfl
  | gate g =>
    simp only [linearOp]
    split <;> simp

theorem linear_execute_zero (ops : List (BoxOp n)) : execute linearOp ops 0 = 0 := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    change linearOp a (execute linearOp ops 0) = _
    rw [ih,linearOp_zero]

theorem execute_phase_cancel (ops : List (BoxOp n))
    (E : Square n) (e : execute BoxOp.action ops E = 0) (S : Square n) :
    execute BoxOp.action ops (S+E) = execute linearOp ops S := by
  rw [add_comm,execute_affine,e,zero_add]

theorem phase_word_linear (ops : List (BoxOp n)) (A E : Square n)
    (h : ∀ S : Square n, execute BoxOp.action ops (A*S*Aᵀ+E) = S) :
    ∀ S : Square n, execute linearOp ops (A*S*Aᵀ) = S := by
  have zero : execute BoxOp.action ops E = 0 := by simpa using h 0
  intro S
  rw [← execute_phase_cancel ops E zero,h]
end LineReduction

/- TraceProduct -/
open Matrix
namespace LineReduction
variable {n : ℕ}

def linearMatrix : BoxOp n → Square n
  | .gate g => if g.xor then (layerX [g.wire])ᵀ else 1
  | .diag _ _ _ => 1

def wordMatrix (ops : List (BoxOp n)) : Square n :=
  (ops.map linearMatrix).prod

theorem linearOp_congr (a : BoxOp n) (S : Square n) :
    linearOp a S = linearMatrix a * S * (linearMatrix a)ᵀ := by
  cases a with
  | diag => simp [linearOp, linearMatrix]
  | gate g =>
    simp only [linearOp, linearMatrix]
    split <;> simp

theorem execute_linear_congr (ops : List (BoxOp n)) (S : Square n) :
    execute linearOp ops S = wordMatrix ops * S * (wordMatrix ops)ᵀ := by
  induction ops with
  | nil => simp [execute, wordMatrix]
  | cons a ops ih =>
    change linearOp a (execute linearOp ops S) = _
    rw [ih, linearOp_congr]
    simp only [wordMatrix, List.map_cons, List.prod_cons, transpose_mul, Matrix.mul_assoc]

theorem wordMatrix_append (ops more : List (BoxOp n)) :
    wordMatrix (ops ++ more) = wordMatrix ops * wordMatrix more := by
  simp [wordMatrix]

theorem execute_word_affine (ops : List (BoxOp n)) (S : Square n) :
    execute BoxOp.action ops S =
      execute BoxOp.action ops 0 + wordMatrix ops * S * (wordMatrix ops)ᵀ := by
  simpa only [zero_add, execute_linear_congr] using execute_affine ops 0 S

@[simp] theorem linearMatrix_rowOp (t : ℕ) (a b : Fin n) :
    linearMatrix (rowOp t a b) = xorGate a b := by
  simp [linearMatrix, rowOp, layerX, xorGate, transpose_single]

@[simp] theorem linearMatrix_diag (t : ℕ) (a : Fin n) (x : ZMod 2) :
    linearMatrix (.diag t a x) = 1 := rfl

theorem inverseBox_matrix_mul (t : ℕ) (a b : Fin n) (adj : lineAdjacent a b)
    (x : ZMod 2) (box : StairBox) :
    wordMatrix (inverseBox t a b x box) * boxX a b box = 1 := by
  have h₁ := xorGate_sq a b adj
  have h₂ := xorGate_sq b a adj.symm
  cases box with
  | plain => simpa [wordMatrix, inverseBox, boxX] using h₁
  | before =>
    simp only [wordMatrix, inverseBox, List.map_cons, List.prod_cons, List.map_nil,
      List.prod_nil, linearMatrix_rowOp, linearMatrix_diag, Matrix.mul_one, Matrix.one_mul, boxX]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (xorGate a b), h₁, Matrix.one_mul, h₂]
  | after =>
    simp only [wordMatrix, inverseBox, List.map_cons, List.prod_cons, List.map_nil,
      List.prod_nil, linearMatrix_rowOp, linearMatrix_diag, Matrix.mul_one, Matrix.one_mul, boxX]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (xorGate b a), h₂, Matrix.one_mul, h₁]

end LineReduction

/- Cut -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

def cut (n m : ℕ) (S : Square (n + m)) : Rect n m :=
  (selectWire (Fin.castAdd m : Fin n → Fin (n+m)))ᵀ * S *
    selectWire (Fin.natAdd n : Fin m → Fin (n+m))

theorem cut_entry (S : Square (n+m)) (i : Fin n) (j : Fin m) :
    cut n m S i j = S (Fin.castAdd m i) (Fin.natAdd n j) := by
  simp [cut, mul_apply, selectWire]

theorem cut_layer (g : Matching n) (h : Matching m) (hg : Legal g)
    (S : Square (n+m)) :
    cut n m ((layerX (joinLayer g h))ᵀ * S * layerX (joinLayer g h)) =
      layerX g * cut n m S * layerX h := by
  let l : Fin n → Fin (n+m) := Fin.castAdd m
  let r : Fin m → Fin (n+m) := Fin.natAdd n
  have sep (i : Fin n) (j : Fin m) : l i ≠ r j := by
    intro e
    have z := congrArg Fin.val e
    simp [l,r] at z
    omega
  have app : layerX (joinLayer g h) =
      layerX ((flipGates g).map (liftPair l)) * layerX (h.map (liftPair r)) := by
    simp [layerX, joinLayer, l, r]
  have left : layerX (joinLayer g h) * selectWire l = selectWire l * (layerX g)ᵀ := by
    rw [app, Matrix.mul_assoc, select_away r l (fun i j => (sep j i).symm),
      select_layer l (by intro i j e; simpa [l] using e), flip_transpose g hg]
  have right : layerX (joinLayer g h) * selectWire r = selectWire r * layerX h := by
    rw [app, Matrix.mul_assoc, select_layer r (by intro i j e; simpa [r] using e),
      ← Matrix.mul_assoc, select_away l r sep]
  have tr := congrArg Matrix.transpose left
  rw [transpose_mul, transpose_mul, transpose_transpose] at tr
  change (selectWire l)ᵀ * (_ * S * _) * selectWire r =
    layerX g * ((selectWire l)ᵀ * S * selectWire r) * layerX h
  simp only [← Matrix.mul_assoc]
  rw [tr]
  simp only [Matrix.mul_assoc, right]

def descend (gs : ℕ → Matching n) (S : Square n) : ℕ → Square n
  | 0 => S
  | t+1 => (layerX (gs t))ᵀ * descend gs S t * layerX (gs t)

theorem descend_cut (g : ℕ → Matching n) (h : ℕ → Matching m)
    (hg : ∀ t, Legal (g t)) (S : Square (n+m)) (k : ℕ) :
    cut n m (descend (fun t => joinLayer (g t) (h t)) S k) = runBoth g h (cut n m S) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descend, cut_layer _ _ (hg k), ih, runBoth]

theorem undo_layers (gs : ℕ → Matching n) (legal : ∀ t, Legal (gs t))
    (S : Square n) (k d : ℕ) (h : Schedule (descend gs S k) d) : Schedule S (d+k) := by
  induction k generalizing d with
  | zero => exact h
  | succ k ih =>
    have sq := layerX_sq (gs k) (legal k).1 (legal k).2
    have ts := congrArg Matrix.transpose sq
    rw [transpose_mul, transpose_one] at ts
    have step := h.xor (gs k) (legal k)
    rw [descend, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ts, Matrix.one_mul,
      Matrix.mul_assoc, sq, Matrix.mul_one] at step
    rw [show d + (k+1) = d+1+k by omega]
    exact ih _ step

end LineReduction

/- TraceLiftMatrix -/
open Matrix
namespace LineReduction
variable {n m N : ℕ}

theorem linearMatrix_lift_select (f : Fin n → Fin N) (hf : Function.Injective f)
    (a : BoxOp n) :
    linearMatrix (a.lift f) * selectWire f = selectWire f * linearMatrix a := by
  cases a with
  | diag => simp [BoxOp.lift, linearMatrix_diag]
  | gate g =>
    cases h : g.xor
    · simp [linearMatrix, BoxOp.lift, h]
    · simpa [linearMatrix, BoxOp.lift, h, liftPair, layerX, xorGate, transpose_single] using
        select_gate f hf g.wire.2 g.wire.1

theorem linearMatrix_lift_other (f : Fin n → Fin N) (g : Fin m → Fin N)
    (apart : ∀ i j, f i ≠ g j) (a : BoxOp n) :
    linearMatrix (a.lift f) * selectWire g = selectWire g := by
  cases a with
  | diag => simp [BoxOp.lift, linearMatrix_diag]
  | gate u =>
    cases h : u.xor
    · simp [linearMatrix, BoxOp.lift, h]
    · simpa [linearMatrix, BoxOp.lift, h, liftPair, layerX, xorGate, transpose_single] using
        select_away f g apart [(u.wire.2,u.wire.1)]

theorem wordMatrix_lift_select (f : Fin n → Fin N) (hf : Function.Injective f)
    (ops : List (BoxOp n)) :
    wordMatrix (ops.map (BoxOp.lift f)) * selectWire f = selectWire f * wordMatrix ops := by
  induction ops with
  | nil => simp [wordMatrix]
  | cons a ops ih =>
    simp only [List.map_cons, wordMatrix, List.prod_cons] at *
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, linearMatrix_lift_select f hf, Matrix.mul_assoc]

theorem wordMatrix_lift_other (f : Fin n → Fin N) (g : Fin m → Fin N)
    (apart : ∀ i j, f i ≠ g j) (ops : List (BoxOp n)) :
    wordMatrix (ops.map (BoxOp.lift f)) * selectWire g = selectWire g := by
  induction ops with
  | nil => simp [wordMatrix]
  | cons a ops ih =>
    simp only [List.map_cons, wordMatrix, List.prod_cons] at *
    rw [Matrix.mul_assoc, ih, linearMatrix_lift_other f g apart]

theorem selectWire_isometry (f : Fin n → Fin N) (hf : Function.Injective f) :
    (selectWire f)ᵀ * selectWire f = 1 := by
  ext i j
  simp [selectWire, Matrix.one_apply, Matrix.mul_apply, hf.eq_iff, eq_comm]

theorem selectWire_orthogonal (f : Fin n → Fin N) (g : Fin m → Fin N)
    (apart : ∀ i j, f i ≠ g j) : (selectWire f)ᵀ * selectWire g = 0 := by
  ext i j
  simp [selectWire, Matrix.mul_apply, (apart i j).symm]

theorem spread_mul (f : Fin n → Fin N) (hf : Function.Injective f) (A B : Square n) :
    spread f (A*B) = spread f A * spread f B := by
  symm
  calc
    _ = selectWire f * A * ((selectWire f)ᵀ * selectWire f) * B * (selectWire f)ᵀ := by
      simp only [spread, Matrix.mul_assoc]
    _ = _ := by
      rw [selectWire_isometry f hf, Matrix.mul_one]
      simp only [spread, Matrix.mul_assoc]

theorem spread_disjoint_mul (f : Fin n → Fin N) (g : Fin m → Fin N)
    (apart : ∀ i j, f i ≠ g j) (A : Square n) (B : Square m) :
    spread f A * spread g B = 0 := by
  calc
    _ = selectWire f * A * ((selectWire f)ᵀ * selectWire g) * B * (selectWire g)ᵀ := by
      simp only [spread, Matrix.mul_assoc]
    _ = _ := by simp [selectWire_orthogonal f g apart]

def actOn (f : Fin n → Fin N) (A : Square n) : Square N :=
  1 + spread f (A-1)

theorem actOn_eq (f : Fin n → Fin N) (A : Square n) :
    actOn f A = spread f A + (1-spread f 1) := by
  simp only [actOn, spread, Matrix.mul_sub, Matrix.sub_mul]
  abel

@[simp] theorem actOn_one (f : Fin n → Fin N) : actOn f 1 = 1 := by
  simp [actOn, spread]

theorem actOn_mul (f : Fin n → Fin N) (hf : Function.Injective f) (A B : Square n) :
    actOn f (A*B) = actOn f A * actOn f B := by
  symm
  calc
    _ = 1 + spread f ((A-1)+(B-1)+(A-1)*(B-1)) := by
      simp only [actOn, spread_add, spread_mul f hf, Matrix.mul_add, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_one]
      ac_rfl
    _ = _ := by
      have e : A-1+(B-1)+(A-1)*(B-1) = A*B-1 := by noncomm_ring
      rw [e, actOn]

theorem actOn_comm (f : Fin n → Fin N) (g : Fin m → Fin N)
    (apart : ∀ i j, f i ≠ g j) (A : Square n) (B : Square m) :
    actOn f A * actOn g B = actOn g B * actOn f A := by
  simp only [actOn, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    spread_disjoint_mul f g apart, spread_disjoint_mul g f (fun j i => (apart i j).symm), add_zero]
  ac_rfl

theorem actOn_xorGate (f : Fin n → Fin N) (a b : Fin n) :
    actOn f (xorGate a b) = xorGate (f a) (f b) := by
  unfold actOn xorGate
  rw [add_comm (1 : Square n), add_sub_cancel_right, spread_single]

theorem linearMatrix_lift (f : Fin n → Fin N) (a : BoxOp n) :
    linearMatrix (a.lift f) = actOn f (linearMatrix a) := by
  cases a with
  | diag => simp [BoxOp.lift]
  | gate g =>
    cases h : g.xor
    · simp [linearMatrix, BoxOp.lift, h]
    · simpa [BoxOp.lift, h, liftPair, linearMatrix, layerX, xorGate, transpose_single] using
        (actOn_xorGate f g.wire.2 g.wire.1).symm

theorem wordMatrix_lift (f : Fin n → Fin N) (hf : Function.Injective f) (ops : List (BoxOp n)) :
    wordMatrix (ops.map (BoxOp.lift f)) = actOn f (wordMatrix ops) := by
  induction ops with
  | nil => simp [wordMatrix]
  | cons a ops ih =>
    simp only [wordMatrix, List.map_cons, List.prod_cons] at *
    rw [ih, linearMatrix_lift, actOn_mul f hf]

theorem actOn_select (f : Fin n → Fin N) (hf : Function.Injective f) (A : Square n) :
    actOn f A * selectWire f = selectWire f * A := by
  have e : spread f (A-1) * selectWire f = selectWire f * (A-1) := by
    rw [spread, Matrix.mul_assoc (selectWire f * (A-1)),
      selectWire_isometry f hf, Matrix.mul_one]
  rw [actOn, Matrix.add_mul, Matrix.one_mul, e, Matrix.mul_sub, Matrix.mul_one]
  abel

theorem actOn_other (f : Fin n → Fin N) (g : Fin m → Fin N)
    (apart : ∀ i j, f i ≠ g j) (A : Square n) :
    actOn f A * selectWire g = selectWire g := by
  rw [actOn, Matrix.add_mul, Matrix.one_mul, spread, Matrix.mul_assoc,
    selectWire_orthogonal f g apart]
  simp

theorem actOn_transpose (f : Fin n → Fin N) (A : Square n) :
    (actOn f A)ᵀ = actOn f Aᵀ := by
  simp [actOn, spread, transpose_mul, transpose_sub, Matrix.mul_assoc]

/-- The cross block transforms by the paired side basis changes. -/
theorem cut_actOn_pair (A : Square n) (B : Square m) (S : Square (n+m)) :
    let f : Fin n → Fin (n+m) := Fin.castAdd m
    let g : Fin m → Fin (n+m) := Fin.natAdd n
    let M := actOn f A * actOn g B
    cut n m (M * S * Mᵀ) = A * cut n m S * Bᵀ := by
  dsimp only
  let f : Fin n → Fin (n+m) := Fin.castAdd m
  let g : Fin m → Fin (n+m) := Fin.natAdd n
  let M := actOn f A * actOn g B
  have sep (i : Fin n) (j : Fin m) : f i ≠ g j := by
    intro eq
    have e := congrArg Fin.val eq
    simp [f,g] at e
    omega
  have fi : Function.Injective f := by
    intro i j e
    exact Fin.ext (congrArg (Fin.val : Fin (n+m) → ℕ) e)
  have gi : Function.Injective g := by
    intro i j e
    have q := congrArg Fin.val e
    simp [g] at q
    exact Fin.ext q
  have left : Mᵀ * selectWire f = selectWire f * Aᵀ := by
    unfold M
    rw [transpose_mul,actOn_transpose,actOn_transpose,Matrix.mul_assoc,
      actOn_select f fi,← Matrix.mul_assoc,actOn_other g f (fun j i => (sep i j).symm)]
  have right : Mᵀ * selectWire g = selectWire g * Bᵀ := by
    unfold M
    rw [transpose_mul,actOn_transpose,actOn_transpose,Matrix.mul_assoc,
      actOn_other f g sep,actOn_select g gi]
  have t := congrArg Matrix.transpose left
  simp only [transpose_mul,transpose_transpose] at t
  change (selectWire f)ᵀ * (M * S * Mᵀ) * selectWire g =
    A * ((selectWire f)ᵀ * S * selectWire g) * Bᵀ
  calc
    _ = ((selectWire f)ᵀ * M) * S * (Mᵀ * selectWire g) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [t,right]; simp only [Matrix.mul_assoc]

end LineReduction

/- GeneralLift -/
open Matrix
namespace LineReduction
variable {n m N : ℕ}

theorem lifted_offset (f : Fin n → Fin N) (op : BoxOp n) :
    (op.lift f).action 0 = spread f (op.action 0) := by
  cases op with
  | diag t i x =>
    simp only [BoxOp.lift,BoxOp.action,add_zero,spread_single]
  | gate g =>
    cases hg : g.xor
    · simp only [BoxOp.lift,BoxOp.action,TimedGate.action,hg,Bool.false_eq_true,ite_false,
        layerAction,layerX,List.map_nil,List.prod_nil,transpose_one,Matrix.one_mul,Matrix.mul_one,add_zero]
      rw [spread_edges]
      rfl
    · simp [BoxOp.lift,BoxOp.action,TimedGate.action,hg,layerAction,edges,spread]

theorem execute_lift_general (f : Fin n → Fin N) (g : Fin m → Fin N)
    (inj : Function.Injective f) (apart : ∀ i j, f i ≠ g j)
    (ops : List (BoxOp n)) (A : Square n) (B : Square m) :
    execute BoxOp.action (ops.map (BoxOp.lift f)) (spread f A + spread g B) =
      spread f (execute BoxOp.action ops A) + spread g B := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    let M := linearMatrix (a.lift f)
    let C := linearMatrix a
    let X := execute BoxOp.action ops A
    let F := selectWire f
    let G := selectWire g
    have fside : M * F = F * C := linearMatrix_lift_select f inj a
    have gside : M * G = G := linearMatrix_lift_other f g apart a
    have fr := congrArg (fun P : Rect N n => Pᵀ) fside
    have gr := congrArg (fun P : Rect N m => Pᵀ) gside
    rw [transpose_mul,transpose_mul] at fr
    rw [transpose_mul] at gr
    change (a.lift f).action (execute BoxOp.action (ops.map (BoxOp.lift f)) (spread f A + spread g B)) =
      spread f (a.action X) + spread g B
    rw [ih]
    conv_lhs => rw [← zero_add (spread f X + spread g B), action_add, lifted_offset, linearOp_congr]
    conv_rhs => rw [← zero_add X, action_add,linearOp_congr,spread_add]
    change spread f (a.action 0) + M * (spread f X + spread g B) * Mᵀ =
      spread f (a.action 0) + spread f (C*X*Cᵀ) + spread g B
    have l : M * spread f X * Mᵀ = spread f (C*X*Cᵀ) := by
      change M * (F * X * Fᵀ) * Mᵀ = F * (C*X*Cᵀ) * Fᵀ
      calc
        _ = (M*F) * X * (Fᵀ*Mᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [fside,fr]; simp only [Matrix.mul_assoc]
    have r : M * spread g B * Mᵀ = spread g B := by
      change M * (G * B * Gᵀ) * Mᵀ = _
      calc
        _ = (M*G) * B * (Gᵀ*Mᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [gside,gr]; rfl
    rw [Matrix.mul_add,Matrix.add_mul,l,r,add_assoc]

theorem linear_lift_general_away (f : Fin n → Fin N) (g : Fin m → Fin N)
    (apart : ∀ i j, f i ≠ g j)
    (ops : List (BoxOp n)) (B : Square m) :
    execute linearOp (ops.map (BoxOp.lift f)) (spread g B) = spread g B := by
  rw [execute_linear_congr]
  let M := wordMatrix (ops.map (BoxOp.lift f))
  let G := selectWire g
  have e : M*G=G := wordMatrix_lift_other f g apart ops
  have t := congrArg (fun P : Rect N m => Pᵀ) e
  rw [transpose_mul] at t
  change M*(G*B*Gᵀ)*Mᵀ=_
  calc
    _ = (M*G)*B*(Gᵀ*Mᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [e,t]; rfl

theorem lift_pair_general (f : Fin n → Fin N) (g : Fin m → Fin N)
    (fi : Function.Injective f) (gi : Function.Injective g) (apart : ∀ i j, f i ≠ g j)
    (p : List (BoxOp n)) (q : List (BoxOp m))
    (E : Square n) (F : Square m)
    (pe : execute BoxOp.action p E = 0) (qf : execute BoxOp.action q F = 0)
    (S : Square N) :
    execute BoxOp.action ((p.map (BoxOp.lift f)) ++ (q.map (BoxOp.lift g)))
      (S + (spread f E + spread g F)) =
    execute linearOp ((p.map (BoxOp.lift f)) ++ (q.map (BoxOp.lift g))) S := by
  have zp : execute BoxOp.action (p.map (BoxOp.lift f)) (spread f E) = 0 := by
    have e := execute_lift_general f g fi apart p E (0 : Square m)
    simpa [pe,spread] using e
  have zq : execute BoxOp.action (q.map (BoxOp.lift g)) (spread g F) = 0 := by
    have e := execute_lift_general g f gi (fun j i => (apart i j).symm) q F (0 : Square n)
    simpa [qf,spread] using e
  rw [← add_assoc,execute_append,execute_append,execute_phase_cancel _ _ zq,
    linear_execute_add,linear_lift_general_away g f (fun j i => (apart i j).symm) q E,
    execute_phase_cancel _ _ zp]
end LineReduction

/- FourBoxLift -/
open Matrix
namespace LineReduction
variable {n N : ℕ}

@[simp] theorem BoxOp.lift_retime (f : Fin n → Fin N) (r : ℕ → ℕ) (a : BoxOp n) :
    (a.retime r).lift f = (a.lift f).retime r := by
  cases a <;> rfl

theorem inverseBox_retime_shift (s t : ℕ) (a b : Fin n) (x : ZMod 2)
    (box : StairBox) :
    (inverseBox s a b x box).map (BoxOp.retime (fun u => t + (u-s))) =
      inverseBox t a b x box := by
  cases box <;> simp [inverseBox,BoxOp.retime,rowOp]

theorem execute_lifted_inverseBox_time (f : Fin n → Fin N) (s t : ℕ)
    (a b : Fin n) (x : ZMod 2) (box : StairBox) (S : Square N) :
    execute BoxOp.action ((inverseBox s a b x box).map (BoxOp.lift f)) S =
      execute BoxOp.action ((inverseBox t a b x box).map (BoxOp.lift f)) S := by
  rw [← inverseBox_retime_shift s t a b x box,List.map_map]
  have eq :
      (inverseBox s a b x box).map (BoxOp.lift f ∘ BoxOp.retime (fun u => t + (u-s))) =
      ((inverseBox s a b x box).map (BoxOp.lift f)).map (BoxOp.retime (fun u => t + (u-s))) := by
    simp [List.map_map,Function.comp_def]
  rw [eq, execute_retime]

theorem execute_lifted_inverseBox4 (f : Fin n → Fin N) (s t : ℕ)
    (a b : Fin n) (x : ZMod 2) (box : StairBox) (S : Square N) :
    execute BoxOp.action ((inverseBox4 t a b x box).map (BoxOp.lift f)) S =
      execute BoxOp.action ((inverseBox s a b x box).map (BoxOp.lift f)) S :=
  execute_lifted_inverseBox_time f _ _ _ _ _ _ _

theorem execute_lifted_flatMap_ops4 (f : Fin n → Fin N) (bs : List (PlannedBox n))
    (S : Square N) :
    execute BoxOp.action ((bs.flatMap PlannedBox.ops4).map (BoxOp.lift f)) S =
      execute BoxOp.action ((bs.flatMap PlannedBox.ops).map (BoxOp.lift f)) S := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    simp only [List.flatMap_cons,List.map_append,execute_append]
    rw [ih]
    exact execute_lifted_inverseBox4 f _ _ _ _ _ _ _

end LineReduction

/- SideChunks -/
open Matrix
namespace LineReduction.GlobalTiming
variable {l r : ℕ}

def sideWire (l r : ℕ) (s : Side) : Fin (width l r s) → Fin (l+r) :=
  match s with
  | .left => Fin.castAdd r
  | .right => Fin.natAdd l ∘ Fin.rev

def sideGap {l r : ℕ} (s : Side) (a : Fin (width l r s)) : ℕ :=
  width l r s-1-a.val

theorem sideWire_bounds (hl : 0 < l) (s : Side) (a b : Fin (width l r s)) (adj : a.val+1 = b.val) :
    let e := (Edge.side s (sideGap s a)).index l
    ((sideWire l r s a).val = e ∧ (sideWire l r s b).val = e+1) ∨
      ((sideWire l r s b).val = e ∧ (sideWire l r s a).val = e+1) := by
  cases s
  · apply Or.inl
    change a.val = l-1-(l-1-a.val) ∧ b.val = l-1-(l-1-a.val)+1
    have al : a.val < l := a.isLt
    omega
  · apply Or.inr
    change l+(r-(b.val+1)) = l-1+(r-1-a.val) ∧
      l+(r-(a.val+1)) = l-1+(r-1-a.val)+1
    have ar : a.val < r := a.isLt
    have br : b.val < r := b.isLt
    omega

structure LocalBox (n : ℕ) where
  a : Fin n
  b : Fin n
  kind : Option (StairBox × ZMod 2)
  old : ℕ

def LocalBox.ops (b : LocalBox n) : List (BoxOp n) :=
  match b.kind with
  | none => [.gate ⟨3*b.old+2,(b.a,b.b),false⟩]
  | some (kind,bit) => inverseBox (3*b.old) b.a b.b bit kind

theorem execute_local_zip {n N : ℕ} (f : Fin n → Fin N) (bs : List (LocalBox n))
    (p : LocalBox n → Prop) (h : ∀ b ∈ bs,p b)
    (g : ∀ b, p b → List (BoxOp N))
    (ok : ∀ b hb (S : Square N), execute BoxOp.action (g b hb) S =
      execute BoxOp.action (b.ops.map (BoxOp.lift f)) S)
    (S : Square N) :
    execute BoxOp.action ((bs.pmap g h).flatten) S =
      execute BoxOp.action ((bs.flatMap LocalBox.ops).map (BoxOp.lift f)) S := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    rw [List.pmap_cons,List.flatten_cons,List.flatMap_cons,List.map_append,
      execute_append,execute_append,ok,ih]
def localChunk (hl : 0 < l) (s : Side) (b : LocalBox (width l r s))
    (label : Box) (valid : label.Valid l r) (edge : label.edge = .side s (sideGap s b.a))
    (adj : b.a.val+1 = b.b.val) : Chunk l r :=
  let direction :
      ((sideWire l r s b.a).val = label.edge.index l ∧ (sideWire l r s b.b).val = label.edge.index l+1) ∨
      ((sideWire l r s b.b).val = label.edge.index l ∧ (sideWire l r s b.a).val = label.edge.index l+1) :=
    edge.symm ▸ sideWire_bounds hl s b.a b.b adj
  match b.kind with
  | none => czChunkDir label valid (sideWire l r s b.a) (sideWire l r s b.b) direction
  | some (kind,bit) => stairChunkDir label valid (sideWire l r s b.a) (sideWire l r s b.b) direction bit kind

@[simp] theorem localChunk_label (hl : 0 < l) (s : Side) (b : LocalBox (width l r s))
    (label : Box) (valid : label.Valid l r) (edge : label.edge = .side s (sideGap s b.a))
    (adj : b.a.val+1 = b.b.val) :
    (localChunk hl s b label valid edge adj).label = label := by
  unfold localChunk
  split <;> rfl

theorem execute_localChunk (hl : 0 < l) (s : Side) (b : LocalBox (width l r s))
    (label : Box) (valid : label.Valid l r) (edge : label.edge = .side s (sideGap s b.a))
    (adj : b.a.val+1 = b.b.val) (S : Square (l+r)) :
    execute BoxOp.action (localChunk hl s b label valid edge adj).ops S =
      execute BoxOp.action (b.ops.map (BoxOp.lift (sideWire l r s))) S := by
  cases hk : b.kind with
  | none =>
    simp [localChunk,LocalBox.ops,hk,execute,BoxOp.lift,liftPair,BoxOp.action,TimedGate.action]
  | some pair =>
    obtain ⟨kind,bit⟩ := pair
    simp only [localChunk,LocalBox.ops,hk,stairChunkDir_ops]
    have e : inverseBox4 (label.clock l r) (sideWire l r s b.a) (sideWire l r s b.b) bit kind =
        (inverseBox4 (label.clock l r) b.a b.b bit kind).map (BoxOp.lift (sideWire l r s)) := by
      cases kind <;> rfl
    rw [e]
    exact execute_lifted_inverseBox4 _ _ _ _ _ _ _ _
theorem side_chunks {α : Type*} (hl : 0 < l) (s : Side)
    (bs : List α) (box : α → LocalBox (width l r s)) (label : α → Box)
    (ok : ∀ b ∈ bs, (label b).Valid l r ∧
      (label b).edge = .side s (sideGap s (box b).a) ∧ (box b).a.val+1 = (box b).b.val) :
    ∃ cs : List (Chunk l r), cs.map Chunk.label = bs.map label ∧
      ∀ S : Square (l+r),
        execute BoxOp.action (cs.flatMap Chunk.ops) S =
          execute BoxOp.action ((bs.flatMap (LocalBox.ops ∘ box)).map (BoxOp.lift (sideWire l r s))) S := by
  induction bs with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | cons a bs ih =>
    obtain ⟨cs,ls,eq⟩ := ih (fun b hb => ok b (by simp [hb]))
    obtain ⟨va,ea,adj⟩ := ok a List.mem_cons_self
    let top := localChunk hl s (box a) (label a) va ea adj
    refine ⟨top::cs,by simp [top,ls],fun S => ?_⟩
    simp only [List.flatMap_cons,List.map_append,execute_append,eq,Function.comp_apply]
    exact execute_localChunk hl s (box a) (label a) va ea adj _
end LineReduction.GlobalTiming

/- Balanced -/
open Matrix
namespace LineReduction
variable {n m d : ℕ}

theorem descend_symm (gs : ℕ → Matching n) (S : Square n) (hs : Sᵀ = S) (k : ℕ) :
    (descend gs S k)ᵀ = descend gs S k := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [descend, transpose_mul, transpose_mul, transpose_transpose, ih, Matrix.mul_assoc]

theorem undo_ready (gs : ℕ → Matching n) (legal : ∀ t, Legal (gs t))
    (S : Square n) (k : ℕ) (h : Ready (descend gs S k) d) : Ready S (d+k) := by
  induction k generalizing d with
  | zero => exact h
  | succ k ih =>
    have sq := layerX_sq (gs k) (legal k).1 (legal k).2
    have ts := congrArg Matrix.transpose sq
    rw [transpose_mul, transpose_one] at ts
    have hg : lineCnotLayer (linearGate (layerX (gs k))) :=
      ⟨gs k,(legal k).1,(legal k).2,(layer_blocks _ (legal k).2).symm⟩
    obtain ⟨A,eq,step⟩ := congruence_layer _ h hg
    have e : layerX (gs k) = A := (fromBlocks_inj.mp eq).1
    rw [← e, descend, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ts, Matrix.one_mul,
      Matrix.mul_assoc, sq, Matrix.mul_one] at step
    rw [show d + (k+1) = 1+d+k by omega]
    exact ih step

def TriangularCut (n m : ℕ) (S : Square (n+m)) : Prop :=
  ∃ (L : Square n) (P : Rect n m) (R : Square m),
    UnitLower L ∧ PartialPerm P ∧ UnitLower R ∧ Packed P ∧ cut n m S = L * P * R

theorem reduce_cut (S : Square (n+m)) (hs : Sᵀ = S) :
    ∃ gs : ℕ → Matching (n+m), (∀ k, Legal (gs k)) ∧
      (descend gs S (max n m))ᵀ = descend gs S (max n m) ∧
      TriangularCut n m (descend gs S (max n m)) := by
  obtain ⟨g,h,L,P,R,hg,hh,hl,hp,hr,pack,_,eq⟩ := residual_depth (cut n m S)
  refine ⟨fun t => joinLayer (g t) (h t), fun t => join_legal (hg t) (hh t),
    descend_symm _ S hs _, L,P,R,hl,hp,hr,pack,?_⟩
  rw [descend_cut _ _ hg, eq]

theorem balanced_suffices
    (boxes : ∀ n m : ℕ, m ≤ n → n ≤ m + 1 → 0 < n →
      ∀ S : Square (n+m), Sᵀ = S → TriangularCut n m S →
      Ready S (2 * (n + 1))) : CCC2Statement := by
  apply graph_iff.mpr
  intro k hk
  obtain ⟨n,m,hm,hn,hnp,hk',he⟩ : ∃ n m : ℕ, m ≤ n ∧ n ≤ m+1 ∧ 0 < n ∧
      k = n+m ∧ (k+1)/2 = n := by
    exact ⟨(k+1)/2,k/2,by omega,by omega,by omega,by omega,rfl⟩
  subst k
  intro S hs
  obtain ⟨gs,hg,sym,tri⟩ := reduce_cut (n:=n) (m:=m) S hs
  have prep := boxes n m hm hn hnp _ sym tri
  obtain ⟨V,W,hv,hw,e⟩ := undo_ready gs hg S (max n m) prep
  exact ⟨V,W,synth_mono hv (by omega),hw,e⟩
end LineReduction

/- JoinSweep -/
open Matrix
namespace LineReduction
variable {n m k d : ℕ}

inductive Sweep (n : ℕ) : Square n → ℕ → Prop where
  | startLayer : Sweep n 1 0
  | push {A : Square n} {t : ℕ} (h : Sweep n A t) (g : Matching n) (hg : Legal g) :
      Sweep n (layerX g * A) (t+1)

theorem Sweep.pad {A : Square n} (s : Sweep n A k) (e : k ≤ d) : Sweep n A d := by
  induction d, e using Nat.le_induction with
  | base => exact s
  | succ t _ ih =>
    have h := Sweep.push ih [] (by simp [Legal])
    simpa [layerX] using h

theorem Sweep.gate {A : Square n} (s : Sweep n A k) (a b : Fin n)
    (adj : lineAdjacent a b) : Sweep n (xorGate a b * A) (k+1) := by
  have h := Sweep.push s [(a,b)] ⟨by simpa using adj, by simp⟩
  simpa [layerX] using h

theorem StairPath.sweep {A : Square n} (p : StairPath n k A) : Sweep n A (2*k) := by
  induction p with
  | start => simpa using (Sweep.startLayer (n:=n))
  | step _ a b lo hi box ih =>
    have adj : lineAdjacent a b := Or.inl (by omega)
    rw [Nat.mul_succ]
    cases box with
    | plain => exact (ih.gate a b adj).pad (by omega)
    | before => rw [boxX, Matrix.mul_assoc]; exact (ih.gate b a adj.symm).gate a b adj
    | after => rw [boxX, Matrix.mul_assoc]; exact (ih.gate a b adj).gate b a adj.symm

theorem sweep_cut {A : Square n} {B : Square m}
    (ha : Sweep n A k) (hb : Sweep m B k)
    (S : Square (n+m)) (sym : Sᵀ = S) :
    ∃ T : Square (n+m), Tᵀ = T ∧ cut n m T = A * cut n m S * reverseTranspose B ∧
      ∀ t, Ready T t → Ready S (t+k) := by
  induction k generalizing A B with
  | zero =>
    cases ha
    cases hb
    exact ⟨S,sym,by simp,fun _ h => h⟩
  | succ k ih =>
    cases ha with
    | push pa g hg =>
      cases hb with
      | push pb h hh =>
        obtain ⟨U,su,cu,back⟩ := ih pa pb
        let gs := fun _ : ℕ => joinLayer g (reverseMatching h)
        have legal : ∀ t, Legal (gs t) := fun _ => join_legal hg hh.reverseMatching
        refine ⟨descend gs U 1,descend_symm gs U su 1,?_,?_⟩
        · rw [descend,descend]
          unfold gs
          rw [cut_layer _ _ hg, cu, reverseTranspose_mul, reverseTranspose_layerX]
          simp only [Matrix.mul_assoc]
        · intro t ht
          have r := back _ (undo_ready gs legal U 1 ht)
          rwa [show t + (k+1) = t+1+k by omega]
end LineReduction

/- ReverseSweep -/
open Matrix
namespace LineReduction
variable {n m k : ℕ}

/-- Reverse both wire index orders while leaving the matrix multiplication order intact. -/
def mirrorMatrix (A : Rect n m) : Rect n m := A.submatrix Fin.rev Fin.rev

@[simp] theorem mirrorMatrix_apply (A : Rect n m) (i : Fin n) (j : Fin m) :
    mirrorMatrix A i j = A i.rev j.rev := rfl

@[simp] theorem mirrorMatrix_twice (A : Rect n m) : mirrorMatrix (mirrorMatrix A) = A := by
  ext i j
  simp

@[simp] theorem mirrorMatrix_one (n : ℕ) : mirrorMatrix (1 : Square n) = 1 := by
  ext i j
  simp [Matrix.one_apply,Fin.rev_injective.eq_iff]

theorem mirrorMatrix_mul (A : Rect n m) (B : Rect m k) :
    mirrorMatrix (A * B) = mirrorMatrix A * mirrorMatrix B :=
  (submatrix_mul_equiv A B Fin.rev Fin.revPerm Fin.rev).symm

theorem reverseTranspose_mirrorMatrix (A : Rect n m) :
    reverseTranspose (mirrorMatrix A) = Aᵀ := by
  ext i j
  simp

theorem mirrorMatrix_xorGate (a b : Fin n) :
    mirrorMatrix (xorGate a b) = xorGate a.rev b.rev := by
  ext i j
  have rev_eq (x y : Fin n) : x = y.rev ↔ x.rev = y := by
    rw [← Fin.rev_injective.eq_iff (a := x) (b := y.rev),Fin.rev_rev]
  have ones := congrFun (congrFun (mirrorMatrix_one n) i) j
  change (1 : Square n) i.rev j.rev = (1 : Square n) i j at ones
  simp only [mirrorMatrix_apply,xorGate,Matrix.add_apply,ones,Matrix.single_apply,rev_eq]

/-- Reflect control and target labels without interchanging their roles. -/
def mirrorGate (g : Fin n × Fin n) : Fin n × Fin n := (g.1.rev,g.2.rev)

def mirrorMatching (g : Matching n) : Matching n := g.map mirrorGate

@[simp] theorem mirrorGate_twice (g : Fin n × Fin n) : mirrorGate (mirrorGate g) = g := by
  cases g
  simp [mirrorGate]

@[simp] theorem mirrorMatching_twice (g : Matching n) : mirrorMatching (mirrorMatching g) = g := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    change mirrorGate (mirrorGate a) :: mirrorMatching (mirrorMatching g) = a :: g
    rw [mirrorGate_twice,ih]

theorem mirrorMatching_layerX (g : Matching n) :
    mirrorMatrix (layerX g) = layerX (mirrorMatching g) := by
  induction g with
  | nil => simp [layerX,mirrorMatching]
  | cons p g ih =>
    change mirrorMatrix (xorGate p.1 p.2 * layerX g) =
      xorGate p.1.rev p.2.rev * layerX (mirrorMatching g)
    rw [mirrorMatrix_mul,mirrorMatrix_xorGate,ih]

theorem Legal.mirrorMatching {g : Matching n} (h : Legal g) :
    Legal (LineReduction.mirrorMatching g) := by
  constructor
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have e := h.1 p hp
    simp only [lineAdjacent, mirrorGate,Fin.val_rev] at *
    omega
  · apply List.pairwise_map.mpr
    exact h.2.imp fun {_ _} e => ⟨Fin.rev_injective.ne e.1,Fin.rev_injective.ne e.2.1,
      Fin.rev_injective.ne e.2.2.1,Fin.rev_injective.ne e.2.2.2⟩

theorem Sweep.mirror {A : Square n} (h : Sweep n A k) : Sweep n (mirrorMatrix A) k := by
  induction h with
  | startLayer => simpa only [mirrorMatrix_one] using (Sweep.startLayer (n:=n))
  | push _ g hg ih =>
    rw [mirrorMatrix_mul,mirrorMatching_layerX]
    exact Sweep.push ih (mirrorMatching g) (Legal.mirrorMatching hg)

theorem mirrorMatrix_mulVec (A : Rect n m) (v : Fin m → ZMod 2) :
    (mirrorMatrix A) *ᵥ (v ∘ Fin.rev) = (A *ᵥ v) ∘ Fin.rev := by
  funext i
  simp only [mulVec,dotProduct,mirrorMatrix_apply,Function.comp_apply]
  apply Fintype.sum_equiv Fin.revPerm
  intro j
  rfl

/-- Apply the left and right sweeps as ordinary changes of basis on the cut. -/
theorem sweep_cut_direct {A : Square n} {B : Square m}
    (ha : Sweep n A k) (hb : Sweep m B k)
    (S : Square (n+m)) (sym : Sᵀ = S) :
    ∃ T : Square (n+m), Tᵀ = T ∧ cut n m T = A * cut n m S * Bᵀ ∧
      ∀ t, Ready T t → Ready S (t+k) := by
  obtain ⟨T,hs,hcut,back⟩ := sweep_cut ha hb.mirror S sym
  exact ⟨T,hs,by simpa only [reverseTranspose_mirrorMatrix] using hcut,back⟩

theorem sweep_cut_vecMulVec (A : Square n) (B : Square m)
    (u : Fin n → ZMod 2) (v : Fin m → ZMod 2) :
    A * vecMulVec u v * Bᵀ = vecMulVec (A *ᵥ u) (B *ᵥ v) := by
  rw [mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

end LineReduction

/- ReflectedLift -/
open Matrix
namespace LineReduction
variable {n m N : ℕ}

theorem spread_rev (f : Fin n → Fin N) (A : Square n) :
    spread (f ∘ Fin.rev) A = spread f (mirrorMatrix A) := by
  let F := selectWire f
  have e : selectWire (f ∘ Fin.rev) = F.submatrix id Fin.rev := rfl
  rw [spread,e,transpose_submatrix]
  have l : F.submatrix id Fin.rev * A = (F * A.submatrix Fin.rev id).submatrix id id := by
    have z := submatrix_mul_equiv F (A.submatrix Fin.rev id) id Fin.revPerm id
    simpa [Fin.revPerm,submatrix_submatrix,Function.comp_def,show (fun i : Fin n => i) = id from rfl] using z
  have r : (F * A.submatrix Fin.rev id) * Fᵀ.submatrix Fin.rev id =
      ((F * A.submatrix Fin.rev id).submatrix id Fin.rev * Fᵀ).submatrix id id := by
    have z := submatrix_mul_equiv ((F * A.submatrix Fin.rev id).submatrix id Fin.rev)
      Fᵀ id Fin.revPerm id
    simpa [Fin.revPerm,submatrix_submatrix,Function.comp_def,show (fun i : Fin n => i) = id from rfl] using z
  rw [l]
  simp only [submatrix_id_id]
  rw [r]
  simp only [submatrix_id_id]
  have e' : (F * A.submatrix Fin.rev id).submatrix id Fin.rev = F * mirrorMatrix A := by
    ext i j
    rfl
  rw [e']
  rfl

theorem actOn_rev (f : Fin n → Fin N) (A : Square n) :
    actOn (f ∘ Fin.rev) A = actOn f (mirrorMatrix A) := by
  rw [actOn_eq,actOn_eq,spread_rev,spread_rev]
  simp

theorem pair_inverse (f : Fin n → Fin N) (g : Fin m → Fin N)
    (fi : Function.Injective f) (gi : Function.Injective g) (apart : ∀ i j, f i ≠ g j)
    (A : Square n) (B : Square m) (p : List (BoxOp n)) (q : List (BoxOp m))
    (E : Square n) (F : Square m)
    (pe : execute BoxOp.action p E = 0) (qe : execute BoxOp.action q F = 0)
    (pa : wordMatrix p * A = 1) (qb : wordMatrix q * B = 1) (S : Square N) :
    let M := actOn f A * actOn (g ∘ Fin.rev) B
    execute BoxOp.action (p.map (BoxOp.lift f) ++ q.map (BoxOp.lift (g ∘ Fin.rev)))
      (M*S*Mᵀ + (spread f E + spread g (mirrorMatrix F))) = S := by
  dsimp only
  have gri : Function.Injective (g ∘ Fin.rev) := gi.comp Fin.rev_injective
  have sep : ∀ i j, f i ≠ (g ∘ Fin.rev) j := fun i j => apart i j.rev
  rw [← spread_rev g F,lift_pair_general f (g ∘ Fin.rev) fi gri sep p q E F pe qe]
  rw [execute_linear_congr]
  let M := actOn f A * actOn (g ∘ Fin.rev) B
  let W := wordMatrix (p.map (BoxOp.lift f) ++ q.map (BoxOp.lift (g ∘ Fin.rev)))
  have e : W*M=1 := by
    dsimp only [W,M]
    rw [wordMatrix_append, wordMatrix_lift f fi,wordMatrix_lift _ gri]
    calc
      _ = (actOn f (wordMatrix p) * actOn f A) *
          (actOn (g ∘ Fin.rev) (wordMatrix q) * actOn (g ∘ Fin.rev) B) := by
        rw [Matrix.mul_assoc,← Matrix.mul_assoc (actOn (g ∘ Fin.rev) _),
          ← actOn_comm f (g ∘ Fin.rev) sep A (wordMatrix q)]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [← actOn_mul f fi, ← actOn_mul _ gri,pa,qb,actOn_one,actOn_one,Matrix.one_mul]
  change W*(M*S*Mᵀ)*Wᵀ = _
  calc
    W*(M*S*Mᵀ)*Wᵀ = (W*M)*S*(W*M)ᵀ := by simp only [transpose_mul,Matrix.mul_assoc]
    _ = _ := by rw [e,transpose_one,Matrix.one_mul,Matrix.mul_one]
end LineReduction

/- SplitBlocks -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

theorem side_separate (i : Fin n) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro e
  have x := congrArg Fin.val e
  simp at x
  omega

def leftBlock (n m : ℕ) (S : Square (n+m)) : Square n :=
  S.submatrix (Fin.castAdd m) (Fin.castAdd m)

def rightBlock (n m : ℕ) (S : Square (n+m)) : Square m :=
  S.submatrix (Fin.natAdd n) (Fin.natAdd n)

theorem split_blocks (S : Square (n+m)) (sym : Sᵀ = S) (cross : cut n m S = 0) :
    S = spread (Fin.castAdd m) (leftBlock n m S) +
      spread (Fin.natAdd n) (rightBlock n m S) := by
  have lc : Function.Injective (Fin.castAdd m : Fin n → Fin (n+m)) := by
    intro i j h
    exact Fin.ext (congrArg (Fin.val : Fin (n+m) → ℕ) h)
  have rc : Function.Injective (Fin.natAdd n : Fin m → Fin (n+m)) := by
    intro i j h
    have e := congrArg Fin.val h
    simp at e
    exact Fin.ext e
  have trl := spread_symm (Fin.castAdd m) (leftBlock n m S)
    (by rw [leftBlock,transpose_submatrix,sym])
  have trr := spread_symm (Fin.natAdd n) (rightBlock n m S)
    (by rw [rightBlock,transpose_submatrix,sym])
  have zero (i : Fin n) (j : Fin m) : S (Fin.castAdd m i) (Fin.natAdd n j) = 0 := by
    rw [← cut_entry S,cross,Matrix.zero_apply]
  ext i j
  rw [Matrix.add_apply]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [spread_entry _ lc,spread_zero (Fin.natAdd n) _ _ _ (side_separate i),add_zero]
      rfl
    | right j =>
      rw [zero,spread_zero (Fin.natAdd n) _ _ _ (side_separate i), add_zero]
      rw [← transpose_apply (spread (Fin.castAdd m) (leftBlock n m S)) (Fin.natAdd n j) (Fin.castAdd m i), trl]
      exact (spread_zero (Fin.castAdd m) _ _ _ (fun a => (side_separate a j).symm)).symm
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [← transpose_apply S (Fin.castAdd m j) (Fin.natAdd n i),sym,zero,
        spread_zero (Fin.castAdd m) _ _ _ (fun a => (side_separate a i).symm),zero_add]
      rw [← transpose_apply (spread (Fin.natAdd n) (rightBlock n m S)) (Fin.castAdd m j) (Fin.natAdd n i),trr]
      exact (spread_zero (Fin.natAdd n) _ _ _ (side_separate j)).symm
    | right j =>
      rw [spread_zero (Fin.castAdd m) _ _ _ (fun a => (side_separate a i).symm),
        spread_entry _ rc,zero_add]
      rfl
end LineReduction

/- TraceValid -/
namespace LineReduction
variable {n : ℕ}

def SeparatedTimes (ops : List (BoxOp n)) : Prop :=
  ops.Pairwise fun a b => b.time ≤ a.time → lineDisjoint a.support b.support

theorem trace_separated (bs : List (TraceBox n)) (order : bs.Pairwise TraceBox.Before)
    (adj : ∀ b ∈ bs, b.a.val+1 = b.b.val) :
    SeparatedTimes (bs.flatMap TraceBox.ops) := by
  have both : bs.Pairwise (fun u v => TraceBox.Before u v ∧
      u.a.val+1 = u.b.val ∧ v.a.val+1 = v.b.val) := by
    induction bs with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      obtain ⟨front, tail⟩ := List.pairwise_cons.mp order
      exact List.pairwise_cons.mpr ⟨
        fun y hy => ⟨front y hy,adj x List.mem_cons_self,adj y (List.mem_cons_of_mem _ hy)⟩,
        ih tail (fun y hy => adj y (List.mem_cons_of_mem _ hy))⟩
  rw [SeparatedTimes,List.pairwise_flatMap]
  refine ⟨fun u _ => u.ordered.imp (fun {_ _} lt le => (Nat.not_le_of_lt lt le).elim),?_⟩
  exact both.imp fun {_ _} ⟨o,hu,hv⟩ _ hi _ hj clock =>
    TraceBox.op_disjoint o hv hi hj clock hu

theorem trace_range (bs : List (TraceBox n)) (k : ℕ)
    (time : ∀ b ∈ bs,b.time < k)
    (a : BoxOp n) (ha : a ∈ bs.flatMap TraceBox.ops) : a.time < 3*k := by
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp ha
  have x := time b hb
  have y := (b.supports a hm).2.2.2
  omega

theorem trace_legal (bs : List (TraceBox n))
    (adj : ∀ b ∈ bs, b.a.val+1 = b.b.val)
    (g : TimedGate n) (hg : BoxOp.gate g ∈ bs.flatMap TraceBox.ops) :
    lineAdjacent g.wire.1 g.wire.2 ∧ g.slot % 3 ≠ 1 := by
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hg
  exact b.gates (Or.inl (adj b hb)) g hm
end LineReduction

/- SplitParallel -/
open Matrix
namespace LineReduction
variable {n m N : ℕ}

theorem spread_diag (f : Fin n → Fin N) (inj : Function.Injective f)
    (D : Square n) (sym : Dᵀ = D) (diag : ∀ i j, i ≠ j → D i j = 0) :
    ∀ i j, i ≠ j → spread f D i j = 0 := by
  intro i j ne
  by_cases h : ∃ a, i = f a
  · obtain ⟨a,rfl⟩ := h
    by_cases e : ∃ b, j = f b
    · obtain ⟨b,rfl⟩ := e
      exact (spread_entry f inj _ _ _).trans (diag _ _ (fun e => ne (congrArg f e)))
    · push Not at e
      rw [← transpose_apply (spread f D) j (f a), spread_symm f D sym]
      exact spread_zero _ _ _ _ e
  · push Not at h
    exact spread_zero _ _ _ _ h

theorem separated_lift (f : Fin n → Fin N) (inj : Function.Injective f)
    (ops : List (BoxOp n)) (h : SeparatedTimes ops) : SeparatedTimes (ops.map (BoxOp.lift f)) := by
  rw [SeparatedTimes,List.pairwise_map]
  refine h.imp fun {a b} h hh => ?_
  simp only [BoxOp.lift_time] at hh
  rw [BoxOp.lift_support,BoxOp.lift_support]
  obtain ⟨u,v,w,x⟩ := h hh
  exact ⟨inj.ne u,inj.ne v,inj.ne w,inj.ne x⟩

theorem split_parallel (S : Square (n+m)) (sym : Sᵀ = S) (cross : cut n m S = 0) :
    Ready S (2*(max n m-1)) := by
  let f : Fin n → Fin (n+m) := Fin.castAdd m
  let g : Fin m → Fin (n+m) := Fin.natAdd n
  let L := leftBlock n m S
  let R := rightBlock n m S
  have lf : ∀ i, (f i).val = 0+i.val := by simp [f]
  have rg : ∀ i, (g i).val = n+i.val := by simp [g]
  have fi : Function.Injective f := by
    intro i j h; exact Fin.ext (congrArg (Fin.val : Fin (n+m) → ℕ) h)
  have gi : Function.Injective g := by
    intro i j h
    have e := congrArg (Fin.val : Fin (n+m) → ℕ) h
    rw [rg,rg] at e
    omega
  have sep : ∀ i j, f i ≠ g j := side_separate
  have sl : Lᵀ = L := by
    change (leftBlock n m S)ᵀ = leftBlock n m S
    rw [leftBlock,transpose_submatrix,sym]
  have sr : Rᵀ = R := by
    change (rightBlock n m S)ᵀ = rightBlock n m S
    rw [rightBlock,transpose_submatrix,sym]
  obtain ⟨DL,ls,sDL,dDL,ol,tl,el⟩ := within_trace n 0 (by omega) L sl
    (fun i _ h _ => (Nat.not_le_of_lt i.isLt h).elim)
  obtain ⟨DR,rs,sDR,dDR,ordr,tr,er⟩ := within_trace m 0 (by omega) R sr
    (fun i _ h _ => (Nat.not_le_of_lt i.isLt h).elim)
  let lo := ls.flatMap TraceBox.ops
  let ro := rs.flatMap TraceBox.ops
  let p := lo.map (BoxOp.lift f)
  let q := ro.map (BoxOp.lift g)
  let D := spread f DL + spread g DR
  have dz : Ready D 0 := by
    have sd : Dᵀ = D := by
      simp [D,spread_symm f DL sDL,spread_symm g DR sDR]
    have dec : ∀ i j, i ≠ j → D i j = 0 := by
      intro i j ne
      simp [D,spread_diag f fi DL sDL dDL i j ne,spread_diag g gi DR sDR dDR i j ne]
    simpa using (add_diagonal (empty_graph (n+m) 0) sd dec)
  have pa : SeparatedTimes (p++q) := by
    apply List.pairwise_append.mpr
    refine ⟨separated_lift f fi lo (trace_separated ls ol (fun u hu => (tl u hu).2.1)),
      separated_lift g gi ro (trace_separated rs ordr (fun u hu => (tr u hu).2.1)),?_⟩
    intro a ha b hb _
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    rw [BoxOp.lift_support,BoxOp.lift_support]
    exact ⟨sep _ _,sep _ _,sep _ _,sep _ _⟩
  have legal_l (u : BoxOp n) (hu : u ∈ lo) : u.adjacent := by
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hu
    exact b.adjacent_ops (Or.inl (tl b hb).2.1) u hm
  have legal_r (u : BoxOp m) (hu : u ∈ ro) : u.adjacent := by
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hu
    exact b.adjacent_ops (Or.inl (tr b hb).2.1) u hm
  have e : execute BoxOp.action (p++q) D = S := by
    rw [execute_append]
    unfold D
    rw [add_comm (spread f DL)]
    change execute BoxOp.action p
      (execute BoxOp.action (ro.map (BoxOp.lift g)) (spread g DR + spread f DL)) = S
    rw [execute_lift_spread g f n rg (fun j i => (sep i j).symm) ro DR DL legal_r,er,add_comm (spread g R)]
    change execute BoxOp.action (lo.map (BoxOp.lift f)) (spread f DL + spread g R) = S
    rw [execute_lift_spread f g 0 lf sep lo DL R legal_l,el]
    exact (split_blocks S sym cross).symm
  have prep := free_clock (p++q) (max n m-1) ?_
    (pa.imp fun {_ _} h lt => h lt.le) (pa.imp fun {_ _} h eq => h (by rw [eq])) ?_ ?_ dz
  · simpa [e] using prep
  · intro a ha
    rcases List.mem_append.mp ha with hp | hq
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      rw [BoxOp.lift_time]
      exact (trace_range ls (n-1) (fun u hu => (tl u hu).2.2) u hu).trans_le (by omega)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
      rw [BoxOp.lift_time]
      exact (trace_range rs (m-1) (fun u hu => (tr u hu).2.2) u hu).trans_le (by omega)
  · intro a ha
    rcases List.mem_append.mp ha with hp | hq
    · obtain ⟨u,hu,e⟩ := List.mem_map.mp hp
      change (BoxOp.gate a).adjacent
      rw [← e]
      exact BoxOp.adjacent_lift f 0 lf (legal_l u hu)
    · obtain ⟨u,hu,e⟩ := List.mem_map.mp hq
      change (BoxOp.gate a).adjacent
      rw [← e]
      exact BoxOp.adjacent_lift g n rg (legal_r u hu)
  · intro a ha
    rcases List.mem_append.mp ha with hp | hq
    · obtain ⟨u,hu,e⟩ := List.mem_map.mp hp
      cases u with
      | gate b =>
        cases e
        exact (trace_legal ls (fun u hu => (tl u hu).2.1) b hu).2
      | diag => contradiction
    · obtain ⟨u,hu,e⟩ := List.mem_map.mp hq
      cases u with
      | gate b =>
        cases e
        exact (trace_legal rs (fun u hu => (tr u hu).2.1) b hu).2
      | diag => contradiction
end LineReduction

/- SplitTrace -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

theorem split_trace (S : Square (n+m)) (sym : Sᵀ = S) (cross : cut n m S = 0) :
    ∃ (D : Square (n+m)) (ls : List (TraceBox n)) (rs : List (TraceBox m)),
      Dᵀ = D ∧ (∀ i j, i ≠ j → D i j = 0) ∧
      ls.Pairwise TraceBox.Before ∧ rs.Pairwise TraceBox.Before ∧
      (∀ b ∈ ls, b.a.val+1 = b.b.val ∧ 2*b.round+b.a.val+2 ≤ n) ∧
      (∀ b ∈ rs, b.a.val+1 = b.b.val ∧ 2*b.round+b.a.val+2 ≤ m) ∧
      let f : Fin n → Fin (n+m) := Fin.castAdd m
      let g : Fin m → Fin (n+m) := Fin.natAdd n ∘ Fin.rev
      execute BoxOp.action
        ((ls.flatMap TraceBox.ops).map (BoxOp.lift f) ++ (rs.flatMap TraceBox.ops).map (BoxOp.lift g)) D = S := by
  let f : Fin n → Fin (n+m) := Fin.castAdd m
  let g : Fin m → Fin (n+m) := Fin.natAdd n ∘ Fin.rev
  let L := leftBlock n m S
  let R := mirrorMatrix (rightBlock n m S)
  have lf : Function.Injective f := by
    intro a b h
    exact Fin.ext (congrArg (Fin.val : Fin (n+m) → ℕ) h)
  have rg : Function.Injective g := by
    intro a b h
    have e := congrArg (Fin.val : Fin (n+m) → ℕ) h
    simp [g] at e
    exact Fin.rev_injective (Fin.ext e)
  have apart (i : Fin n) (j : Fin m) : f i ≠ g j := side_separate i j.rev
  have lSym : Lᵀ = L := by
    unfold L
    rw [leftBlock,transpose_submatrix,sym]
  have rSym : Rᵀ = R := by
    unfold R
    rw [mirrorMatrix,transpose_submatrix,rightBlock,transpose_submatrix,sym]
  obtain ⟨DL,ls,sDL,dDL,ol,tl,el⟩ := within_trace n 0 (by omega) L lSym
    (fun i _ h _ => (Nat.not_le_of_lt i.isLt h).elim)
  obtain ⟨DR,rs,sDR,dDR,ordr,tr,er⟩ := within_trace m 0 (by omega) R rSym
    (fun i _ h _ => (Nat.not_le_of_lt i.isLt h).elim)
  let D := spread f DL + spread g DR
  have sd : Dᵀ = D := by simp [D,spread_symm f DL sDL,spread_symm g DR sDR]
  refine ⟨D,ls,rs,sd,?_,ol,ordr,?_,?_,?_⟩
  · intro i j ne
    simp [D,spread_diag f lf DL sDL dDL i j ne,spread_diag g rg DR sDR dDR i j ne]
  · intro a ha
    obtain ⟨_,adj,h⟩ := tl a ha
    exact ⟨adj,by unfold TraceBox.time at h; omega⟩
  · intro a ha
    obtain ⟨_,adj,h⟩ := tr a ha
    exact ⟨adj,by unfold TraceBox.time at h; omega⟩
  · change execute BoxOp.action
      ((ls.flatMap TraceBox.ops).map (BoxOp.lift f) ++ (rs.flatMap TraceBox.ops).map (BoxOp.lift g)) D = S
    rw [execute_append, show D = spread g DR + spread f DL by exact add_comm _ _]
    rw [execute_lift_general g f rg (fun j i => (apart i j).symm),er,add_comm (spread g R)]
    rw [execute_lift_general f g lf apart,el]
    have e : spread g R = spread (Fin.natAdd n) (rightBlock n m S) := by
      change spread (Fin.natAdd n ∘ Fin.rev) (mirrorMatrix (rightBlock n m S)) = _
      rw [spread_rev,mirrorMatrix_twice]
    rw [e]
    exact (split_blocks S sym cross).symm
end LineReduction

/- InsideChunks -/
open Matrix
namespace LineReduction.GlobalTiming
variable {l r : ℕ}

def insideLabel (s : Side) (b : TraceBox (width l r s)) : Box :=
  .inside s b.round (sideGap s b.a)

def traceLocal (b : TraceBox n) : LocalBox n :=
  ⟨b.a,b.b,b.kind,b.time⟩

@[simp] theorem traceLocal_ops (b : TraceBox n) : (traceLocal b).ops = b.ops := by
  cases h : b.kind
  · simp [traceLocal,LocalBox.ops,TraceBox.ops,h]
  · simp [traceLocal,LocalBox.ops,TraceBox.ops,PlannedBox.ops,h]

theorem inside_chunks (hl : 0 < l) (s : Side) (bs : List (TraceBox (width l r s)))
    (order : bs.Pairwise TraceBox.Before)
    (fit : ∀ b ∈ bs, b.a.val+1 = b.b.val ∧ 2*b.round+b.a.val+2 ≤ width l r s) :
    ∃ cs : List (Chunk l r),
      cs.Pairwise (fun a b => b.label.Before a.label) ∧
      (∀ c ∈ cs, ∃ q d, c.label = .inside s q d) ∧
      ∀ S : Square (l+r), execute BoxOp.action (cs.flatMap Chunk.ops) S =
        execute BoxOp.action ((bs.flatMap TraceBox.ops).map (BoxOp.lift (sideWire l r s))) S := by
  have valid (b) (hb : b ∈ bs) : (insideLabel s b).Valid l r ∧
      (insideLabel s b).edge = .side s (sideGap s (traceLocal b).a) ∧
      (traceLocal b).a.val+1 = (traceLocal b).b.val := by
    obtain ⟨adj,fit⟩ := fit b hb
    refine ⟨?_,rfl,adj⟩
    change 2*b.round+1 ≤ width l r s-1-b.a.val ∧ width l r s-1-b.a.val < width l r s
    omega
  obtain ⟨cs,labels,eq⟩ := side_chunks hl s bs traceLocal (insideLabel s) valid
  refine ⟨cs,?_,?_,?_⟩
  · have im : (bs.map (insideLabel s)).Pairwise (fun a b : Box => b.Before a) := by
      rw [List.pairwise_map]
      refine order.imp fun {a b} h => ?_
      change s ≠ s ∨ a.round < b.round ∨
        (b.round = a.round ∧ sideGap s b.a < sideGap s a.a)
      rcases h with lt | ⟨e,lt⟩
      · exact Or.inr (Or.inl lt)
      · refine Or.inr (Or.inr ⟨e.symm,?_⟩)
        change width l r s-1-b.a.val < width l r s-1-a.a.val
        have ab := b.a.isLt
        omega
    rw [← labels,List.pairwise_map] at im
    exact im
  · intro c hc
    have q : c.label ∈ bs.map (insideLabel s) := by
      rw [← labels]
      exact List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨b,_,e⟩ := List.mem_map.mp q
    exact ⟨b.round,sideGap s b.a,e.symm⟩
  · intro S
    simpa only [Function.comp_def,traceLocal_ops] using eq S

theorem split_chunks (hl : 0 < l) (S : Square (l+r)) (sym : Sᵀ = S) (h : cut l r S = 0) :
    ∃ (D : Square (l+r)) (cs : List (Chunk l r)),
      Ready D 0 ∧ cs.Pairwise (fun a b => b.label.Before a.label) ∧
      (∀ c ∈ cs, ∃ s q d, c.label = .inside s q d) ∧
      execute BoxOp.action (cs.flatMap Chunk.ops) D = S := by
  obtain ⟨D,ls,rs,sd,dd,ol,ordr,tl,tr,back⟩ := split_trace S sym h
  obtain ⟨left,lp,lc,le⟩ := inside_chunks hl .left ls ol tl
  obtain ⟨right,rp,rc,re⟩ := inside_chunks hl .right rs ordr tr
  have dz : Ready D 0 := by simpa using (add_diagonal (empty_graph (l+r) 0) sd dd)
  refine ⟨D,left++right,dz,List.pairwise_append.mpr ⟨lp,rp,?_⟩,?_,?_⟩
  · intro a ha b hb
    obtain ⟨q,d,e⟩ := lc a ha
    obtain ⟨q',d',e'⟩ := rc b hb
    rw [e,e']
    exact Or.inl (by decide)
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact ⟨.left,lc c h⟩
    · exact ⟨.right,rc c h⟩
  · rw [List.flatMap_append,execute_append,re,le]
    exact (execute_append _ _ _ D).symm.trans back
end LineReduction.GlobalTiming

/- CarryStair -/
open Matrix
namespace LineReduction
variable {n : ℕ}

/-- A staircase using only the two-XOR boxes. -/
inductive CarryStair (n : ℕ) : ℕ → Square n → Prop where
  | start : CarryStair n 0 1
  | step {k : ℕ} {A : Square n} (p : CarryStair n k A)
      (a b : Fin n) (lo : a.val = k) (hi : b.val = k+1)
      (box : StairBox) (h : box ≠ .plain) :
      CarryStair n (k+1) (boxX a b box * A)

theorem CarryStair.path {k : ℕ} {A : Square n} (h : CarryStair n k A) :
    StairPath n k A := by
  induction h with
  | start => exact .start
  | step _ a b lo hi box _ ih => exact .step ih a b lo hi box

theorem box_carry (a b : Fin n) (ne : a ≠ b) (v : Fin n → ZMod 2) (ha : v a = 1) :
    ∃ box, box ≠ .plain ∧ (boxX a b box *ᵥ v) a = 0 ∧ (boxX a b box *ᵥ v) b = 1 := by
  by_cases h : v b = 0
  · exact ⟨.after,by decide,by
      simp [boxX, ← mulVec_mulVec, xor_entry,h,ha,ne,ne.symm,CharTwo.add_self_eq_zero]⟩
  have bit : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide
  exact ⟨.before,by decide,by
    simp [boxX, ← mulVec_mulVec, xor_entry,bit _ h,ha,ne,ne.symm,CharTwo.add_self_eq_zero]⟩

theorem carry_prefix (v : Fin n → ZMod 2) (k : ℕ) (hk : k < n) (v0 : v ⟨0,by omega⟩ = 1) :
    ∃ A : Square n, CarryStair n k A ∧ (A *ᵥ v) ⟨k,hk⟩ = 1 ∧
      ∀ i : Fin n, i.val < k → (A *ᵥ v) i = 0 := by
  induction k with
  | zero => exact ⟨1,.start,by simpa using v0,by simp⟩
  | succ k ih =>
    obtain ⟨A,p,one,z⟩ := ih (by omega) v0
    let a : Fin n := ⟨k,by omega⟩
    let b : Fin n := ⟨k+1,by omega⟩
    have av : a.val = k := rfl
    have bv : b.val = k+1 := rfl
    have ne : a ≠ b := by intro e; have h := congrArg Fin.val e; omega
    obtain ⟨box,h,az,bo⟩ := box_carry a b ne (A *ᵥ v) one
    refine ⟨_, .step p a b rfl rfl box h, by rw [← mulVec_mulVec]; exact bo, ?_⟩
    intro i hi
    rw [← mulVec_mulVec]
    by_cases e : i = a
    · exact e.symm ▸ az
    rw [box_other a b _ i e (by omega),z i (by omega)]

theorem CarryStair.untouched_column {k : ℕ} {A : Square n} (p : CarryStair n k A)
    (i j : Fin n) (hj : k < j.val) :
    A i j = (1 : Square n) i j := by
  have eq := p.path.spectator_sparse (Pi.single j 1) (fun r hr => by
    have ne : r ≠ j := by omega
    simp [ne])
  have e := congrFun eq i
  simpa [mulVec,dotProduct,Matrix.one_apply,Pi.single_apply,eq_comm] using e

theorem carry_entries {k : ℕ} {A : Square n} (p : CarryStair n k A) :
    (∀ i j, i.val+1 < j.val → A i j = 0) ∧
    (∀ i j, i.val < k → i.val+1 = j.val → A i j = 1) := by
  induction p with
  | start =>
    exact ⟨fun i j h => by
      have ne : i ≠ j := by omega
      simp [ne],by simp⟩
  | @step k A p a b lo hi box h ih =>
    have ha : a ≠ b := by omega
    have z (j : Fin n) (hj : a.val < j.val) : A a j = 0 := by
      rw [p.untouched_column _ _ (by omega)]
      have ne : a ≠ j := by omega
      simp [ne]
    have r (j : Fin n) : A b j = (1 : Square n) b j := by
      have e := p.path.spectator b (by omega) (Pi.single j 1)
      simpa [mulVec,dotProduct,Matrix.one_apply,Pi.single_apply,eq_comm] using e
    have stepA (j : Fin n) (hj : a.val < j.val) : (boxX a b box * A) a j = A b j := by
      cases box with
      | plain => exact (h rfl).elim
      | before => simp [boxX,Matrix.mul_assoc,xor_row,ha,z j hj]
      | after => simp [boxX,Matrix.mul_assoc,xor_row,ha,z j hj]
    have stepB (j : Fin n) (hj : b.val+1 < j.val) : (boxX a b box * A) b j = 0 := by
      have e : b ≠ j := by omega
      have bz : A b j = 0 := by simp [r,e]
      cases box <;> simp [boxX,Matrix.mul_assoc,xor_row,z j (by omega),bz]
    constructor
    · intro i j ij
      by_cases qa : i = a
      · subst i
        have e : b ≠ j := by omega
        rw [stepA _ (by omega),r]
        simp [e]
      by_cases qb : i = b
      · subst i
        exact stepB j ij
      rw [box_frozen _ _ _ _ qa qb]
      exact ih.1 _ _ ij
    · intro i j ik ij
      by_cases qa : i = a
      · subst i
        have e : j = b := by omega
        rw [stepA _ (by omega),e,r]
        simp
      have qb : i ≠ b := by omega
      rw [box_frozen _ _ _ _ qa qb]
      exact ih.2 _ _ (by omega) ij
end LineReduction

/- SideCarry -/
open Matrix
namespace LineReduction
variable {p m k N : ℕ}

/-- The staircase starts at wire `p`, leaving the first `p`
wires outside every box. -/
inductive WindowStair (p N : ℕ) : ℕ → Square N → Prop where
  | start : WindowStair p N 0 1
  | step {k : ℕ} {A : Square N} (path : WindowStair p N k A)
      (a b : Fin N) (lo : a.val = p+k) (hi : b.val = p+k+1)
      (box : StairBox) :
      WindowStair p N (k+1) (boxX a b box * A)

theorem WindowStair.sweep {A : Square N} (h : WindowStair p N k A) :
    Sweep N A (2*k) := by
  induction h with
  | start => exact .startLayer
  | step _ a b lo hi box ih =>
    have adj : lineAdjacent a b := Or.inl (by omega)
    rw [Nat.mul_succ]
    cases box with
    | plain => exact (ih.gate a b adj).pad (by omega)
    | before =>
      rw [boxX, Matrix.mul_assoc]
      exact (ih.gate b a adj.symm).gate a b adj
    | after =>
      rw [boxX, Matrix.mul_assoc]
      exact (ih.gate a b adj).gate b a adj.symm

theorem WindowStair.prefix_rows {A : Square N} (h : WindowStair p N k A)
    (i j : Fin N) (hi : i.val < p) :
    A i j = (1 : Square N) i j := by
  induction h with
  | start => rfl
  | step _ a b lo up box ih =>
    rw [box_frozen _ _ _ _ (by omega) (by omega), ih]

theorem WindowStair.prefix_cols {A : Square N} (h : WindowStair p N k A)
    (i j : Fin N) (hj : j.val < p) :
    A i j = (1 : Square N) i j := by
  induction h generalizing i with
  | start => rfl
  | @step k A path a b lo up box ih =>
    have eq : (boxX a b box * A) i j = (boxX a b box * (1 : Square N)) i j := by
      simp only [Matrix.mul_apply, ih]
    rw [eq, Matrix.mul_one]
    have ja : a ≠ j := by omega
    have jb : b ≠ j := by omega
    have ab (i : Fin N) : xorGate a b i j = (1 : Square N) i j := by
      simp [xorGate,ja]
    have ba (i : Fin N) : xorGate b a i j = (1 : Square N) i j := by
      simp [xorGate,jb]
    cases box with
    | plain => exact ab i
    | before => simp [boxX,xor_row,ba,Matrix.one_apply,ja]
    | after => simp [boxX,xor_row,ab,Matrix.one_apply,jb]

theorem WindowStair.prefix_vec {A : Square N} (h : WindowStair p N k A)
    (i : Fin N) (hi : i.val < p) (v : Fin N → ZMod 2) :
    (A *ᵥ v) i = v i := by
  unfold mulVec dotProduct
  simp [h.prefix_rows i _ hi,Matrix.one_apply]

abbrev TailStair (p m : ℕ) := WindowStair p (p+m)

/-- Stage `k` carries the first active entry to wire `p+k`.
Every earlier active wire is zero. No hypothesis on the spectator prefix
is needed for this stage. -/
theorem tail_carry_prefix (v : Fin (p+m) → ZMod 2) (k : ℕ) (hk : k < m)
    (v0 : v (Fin.natAdd p ⟨0,by omega⟩) = 1) :
    ∃ A : Square (p+m), TailStair p m k A ∧
      (A *ᵥ v) (Fin.natAdd p ⟨k,hk⟩) = 1 ∧
      ∀ i : Fin (p+m), p ≤ i.val → i.val < p+k → (A *ᵥ v) i = 0 := by
  induction k with
  | zero => exact ⟨1,.start, by simpa using v0, by intro i h₁ h₂; omega⟩
  | succ k ih =>
    obtain ⟨A,path,one,zero⟩ := ih (by omega) v0
    let a : Fin (p+m) := Fin.natAdd p ⟨k,by omega⟩
    let b : Fin (p+m) := Fin.natAdd p ⟨k+1,hk⟩
    have av : a.val = p+k := rfl
    have bv : b.val = p+k+1 := by change p+(k+1)=p+k+1; omega
    obtain ⟨box,_,az,bo⟩ := box_carry a b (by omega) (A *ᵥ v) one
    refine ⟨_,.step path a b av bv box,by rw [← mulVec_mulVec]; exact bo,?_⟩
    intro i ip ik
    rw [← mulVec_mulVec]
    by_cases h : i = a
    · rwa [h]
    rw [box_other _ _ _ _ h (by omega), zero i ip (by omega)]

theorem tail_carry (v : Fin (p+(m+1)) → ZMod 2)
    (hv : v (Fin.natAdd p 0) = 1)
    (hz : ∀ i : Fin (p+(m+1)), i.val < p → v i = 0) :
    ∃ A : Square (p+(m+1)), TailStair p (m+1) m A ∧ Sweep (p+(m+1)) A (2*m) ∧
      A *ᵥ v = Pi.single (Fin.natAdd p (Fin.last m)) 1 ∧
      ∀ i j : Fin (p+(m+1)), i.val < p → A i j = (1 : Square (p+(m+1))) i j := by
  obtain ⟨A,h,one,zero⟩ := tail_carry_prefix v m (by omega) hv
  refine ⟨A,h,h.sweep,?_,h.prefix_rows⟩
  let e := Fin.natAdd p (Fin.last m)
  have ev : e.val = p+m := rfl
  funext i
  change (A *ᵥ v) i = (Pi.single e (1 : ZMod 2) : Fin (p+(m+1)) → ZMod 2) i
  by_cases he : i = e
  · rw [he, Pi.single_eq_same]
    exact one
  rw [Pi.single_eq_of_ne he]
  by_cases hi : i.val < p
  · exact (h.prefix_vec i hi v).trans (hz i hi)
  · exact zero i (by omega) (by omega)
theorem tail_carry_at {N : ℕ} (p : ℕ) (hp : p < N) (v : Fin N → ZMod 2)
    (hv : v ⟨p,hp⟩ = 1) (hz : ∀ i : Fin N, i.val < p → v i = 0) :
    ∃ A : Square N, Sweep N A (2*(N-1-p)) ∧
      A *ᵥ v = Pi.single (⟨N-1,by omega⟩ : Fin N) 1 ∧
      ∀ i j : Fin N, i.val < p → A i j = (1 : Square N) i j := by
  let m := N-1-p
  have e : N = p+(m+1) := by unfold m; omega
  clear_value m
  subst N
  obtain ⟨A,_,s,h,hr⟩ := tail_carry (p:=p) (m:=m) v hv hz
  refine ⟨A,?_,?_,hr⟩
  · convert s using 2; omega
  · have e : Fin.natAdd p (Fin.last m) = (⟨p+(m+1)-1,by omega⟩ : Fin (p+(m+1))) := by
      apply Fin.ext
      simp
    rwa [← e]

/-- Carry from the second active wire while retaining the first box
for later phase corrections. -/
theorem tail_carry_second_prefix (v : Fin (p+m) → ZMod 2) (k : ℕ) (hk : k+1 < m)
    (v0 : v (Fin.natAdd p ⟨0,by omega⟩) = 0)
    (v1 : v (Fin.natAdd p ⟨1,by omega⟩) = 1) :
    ∃ A : Square (p+m), TailStair p m (k+1) A ∧
      (A *ᵥ v) (Fin.natAdd p ⟨k+1,hk⟩) = 1 ∧
      ∀ i : Fin (p+m), p ≤ i.val → i.val < p+k+1 → (A *ᵥ v) i = 0 := by
  induction k with
  | zero =>
    let a : Fin (p+m) := Fin.natAdd p ⟨0,by omega⟩
    let b : Fin (p+m) := Fin.natAdd p ⟨1,hk⟩
    have av : a.val = p := by simp [a]
    have bv : b.val = p+1 := rfl
    have ne : a ≠ b := by omega
    refine ⟨_, .step .start a b av bv .plain,?_,?_⟩
    · change ((xorGate a b * 1) *ᵥ v) b = 1
      rw [Matrix.mul_one,xor_entry]
      simp [show v a = 0 from v0,show v b = 1 from v1]
    · intro i ip iq
      have e : i = a := by omega
      subst i
      change ((xorGate a b * 1) *ᵥ v) a = 0
      rw [Matrix.mul_one,xor_entry]
      simp [ne,show v a = 0 from v0]
  | succ k ih =>
    obtain ⟨A,path,one,zero⟩ := ih (by omega) v0 v1
    let a : Fin (p+m) := Fin.natAdd p ⟨k+1,by omega⟩
    let b : Fin (p+m) := Fin.natAdd p ⟨k+1+1,hk⟩
    have av : a.val = p+(k+1) := rfl
    have bv : b.val = p+(k+1)+1 := by change p+(k+1+1)=p+(k+1)+1; omega
    obtain ⟨box,_,az,bo⟩ := box_carry a b (by omega) (A *ᵥ v) one
    refine ⟨_,.step path a b av bv box,by rw [← mulVec_mulVec]; exact bo,?_⟩
    intro i ip ik
    rw [← mulVec_mulVec]
    by_cases e : i = a
    · rwa [e]
    rw [box_other _ _ _ _ e (by omega),zero i ip (by omega)]
theorem window_carry_at (p : ℕ) (hp : p < N) (v : Fin N → ZMod 2)
    (hv : v ⟨p,hp⟩ = 1) (hz : ∀ i : Fin N, i.val < p → v i = 0) :
    ∃ A : Square N, WindowStair p N (N-1-p) A ∧
      A *ᵥ v = Pi.single (⟨N-1,by omega⟩ : Fin N) 1 := by
  let m := N-1-p
  have e : N = p+(m+1) := by unfold m; omega
  clear_value m
  subst N
  obtain ⟨A,path,_,h,_⟩ := tail_carry (p:=p) (m:=m) v hv hz
  have e : Fin.natAdd p (Fin.last m) = (⟨p+(m+1)-1,by omega⟩ : Fin (p+(m+1))) := by
    apply Fin.ext
    simp
  refine ⟨A, ?_, e ▸ h⟩
  simpa [show p+(m+1)-1-p = m by omega] using path

theorem window_carry_second_at (p : ℕ) (hp : p+1 < N) (v : Fin N → ZMod 2)
    (h₀ : v ⟨p,by omega⟩ = 0) (h₁ : v ⟨p+1,hp⟩ = 1)
    (hz : ∀ i : Fin N, i.val < p → v i = 0) :
    ∃ A : Square N, WindowStair p N (N-1-p) A ∧
      A *ᵥ v = Pi.single (⟨N-1,by omega⟩ : Fin N) 1 := by
  let m := N-2-p
  have e : N = p+(m+2) := by unfold m; omega
  clear_value m
  subst N
  obtain ⟨A,path,one,zero⟩ := tail_carry_second_prefix v m (by omega) h₀ h₁
  refine ⟨A,?_,?_⟩
  · simpa [show p+(m+2)-1-p = m+1 by omega] using path
  · let top : Fin (p+(m+2)) := ⟨p+(m+2)-1,by omega⟩
    have tv : top.val = p+m+1 := by change p+(m+2)-1 = _; omega
    funext i
    change (A *ᵥ v) i = (Pi.single top (1 : ZMod 2) : Fin (p+(m+2)) → ZMod 2) i
    by_cases hit : i = top
    · subst i
      rw [Pi.single_eq_same]
      exact (Fin.ext (by simp [tv]; omega) :
        Fin.natAdd p (⟨m+1,by omega⟩ : Fin (m+2)) = top) ▸ one
    rw [Pi.single_eq_of_ne hit]
    by_cases first : i.val < p
    · exact (path.prefix_vec i first v).trans (hz i first)
    · exact zero i (by omega) (by omega)
end LineReduction

/- CenterSwap -/
open Matrix
namespace LineReduction
variable {n : ℕ}

theorem swapMinus_rows {a b : Fin n} (ne : a ≠ b) (S : Square n) (j : Fin n) :
    (boxX a b .before * S) a j = S a j + S b j ∧
    (boxX a b .before * S) b j = S a j := by
  simp [boxX,Matrix.mul_assoc,xor_row,ne,ne.symm,add_left_comm,
    CharTwo.add_self_eq_zero]

theorem swapPlus_rows {a b : Fin n} (ne : a ≠ b) (S : Square n) (j : Fin n) :
    (boxX a b .after * S) a j = S b j ∧
    (boxX a b .after * S) b j = S a j + S b j := by
  simp only [boxX,Matrix.mul_assoc,xor_row,ne,ne.symm,ite_false,ite_true,add_zero]
  constructor
  · rw [← add_assoc,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  · exact add_comm _ _

def boxCongr (a b : Fin n) (box : StairBox) (S : Square n) :=
  boxX a b box * S * (boxX a b box)ᵀ

theorem boxCongr_away (a b : Fin n) (box : StairBox) (S : Square n) (i j : Fin n)
    (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) :
    boxCongr a b box S i j = S i j := by
  unfold boxCongr
  rw [box_fixed_col _ _ _ _ ja jb,box_frozen _ _ _ _ ia ib]

theorem swapMinus_arms (a b : Fin n) (ne : a ≠ b) (S : Square n)
    (i j : Fin n) (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) :
    boxCongr a b .before S a j = S a j + S b j ∧
    boxCongr a b .before S i b = S i a := by
  constructor
  · unfold boxCongr
    rw [box_fixed_col _ _ _ _ ja jb]
    exact (swapMinus_rows ne S j).1
  · have e := (swapMinus_rows ne (boxX a b .before * S)ᵀ i).2
    rw [boxCongr, ← transpose_apply (boxX a b .before * S * (boxX a b .before)ᵀ) b i, transpose_mul, transpose_transpose, e]
    simp only [transpose_apply]
    rw [box_frozen _ _ _ _ ia ib]

theorem swapPlus_arms (a b : Fin n) (ne : a ≠ b) (S : Square n)
    (i j : Fin n) (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) :
    boxCongr a b .after S a j = S b j ∧
    boxCongr a b .after S i b = S i a + S i b := by
  constructor
  · unfold boxCongr
    rw [box_fixed_col _ _ _ _ ja jb]
    exact (swapPlus_rows ne S j).1
  · have e := (swapPlus_rows ne (boxX a b .after * S)ᵀ i).2
    rw [boxCongr, ← transpose_apply (boxX a b .after * S * (boxX a b .after)ᵀ) b i, transpose_mul, transpose_transpose, e]
    simp only [transpose_apply]
    rw [box_frozen _ _ _ _ ia ib, box_frozen _ _ _ _ ia ib]

theorem swapMinus_center (a b : Fin n) (ne : a ≠ b) (S : Square n) (sym : Sᵀ = S) :
    boxCongr a b .before S a b = S a a + S a b := by
  have e := (swapMinus_rows ne (boxX a b .before * S)ᵀ a).2
  rw [boxCongr, ← transpose_apply (boxX a b .before * S * (boxX a b .before)ᵀ) b a, transpose_mul, transpose_transpose, e]
  simp only [transpose_apply]
  rw [(swapMinus_rows ne S a).1,← transpose_apply S a b,sym]

theorem swapPlus_center (a b : Fin n) (ne : a ≠ b) (S : Square n) :
    boxCongr a b .after S a b = S b a + S b b := by
  have e := (swapPlus_rows ne (boxX a b .after * S)ᵀ a).2
  rw [boxCongr, ← transpose_apply (boxX a b .after * S * (boxX a b .after)ᵀ) b a, transpose_mul, transpose_transpose, e]
  simp only [transpose_apply]
  rw [(swapPlus_rows ne S a).1,(swapPlus_rows ne S b).1]
end LineReduction

/- CenterTransfer -/
open Matrix
namespace LineReduction
variable {n m k : ℕ}

def eraseColumn (B : Rect n m) (b : Fin m) : Rect n m :=
  of fun i j => if j = b then 0 else B i j

theorem erase_mul (U : Rect n k) (V : Rect k m) (b : Fin m) :
    eraseColumn (U * V) b = U * eraseColumn V b := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases e : j = b
  · subst j
    simp [eraseColumn]
  · simp [eraseColumn,e,Matrix.mul_apply]

theorem center_transfer (S : Square (n+m)) (sym : Sᵀ = S) (a : Fin n) (b : Fin m)
    (U : Rect n k) (V : Rect k m) (w : Fin n → ZMod 2) (v : Fin m → ZMod 2)
    (form : cut n m S = U * V + vecMulVec w (Pi.single b 1) + vecMulVec (Pi.single a 1) v) :
    ∃ l r,
    cut n m (boxCongr (Fin.castAdd m a) (Fin.natAdd n b) .before S) =
      U * eraseColumn V b + vecMulVec l (Pi.single b 1) + vecMulVec (Pi.single a 1) r ∧
    (∀ i, i ≠ a → l i = S (Fin.castAdd m i) (Fin.castAdd m a)) ∧
    r b = 0 ∧
    ∀ j, j ≠ b → r j = v j + S (Fin.natAdd n b) (Fin.natAdd n j) := by
  let f : Fin n → Fin (n+m) := Fin.castAdd m
  let g : Fin m → Fin (n+m) := Fin.natAdd n
  let x := f a
  let y := g b
  have ne : x ≠ y := side_separate a b
  let l := fun i => if i = a then S x x + S x y else S (f i) x
  let r := fun j => if j = b then 0 else v j + S y (g j)
  refine ⟨l,r,?_,fun i h => by simp [l,h,x,f],by simp [r],fun j h => by simp [r,h,y,g]⟩
  have injf : Function.Injective f := by
    intro i j eq
    exact Fin.ext (congrArg (Fin.val : Fin (n+m) → ℕ) eq)
  have injg : Function.Injective g := by
    intro i j eq
    have e := congrArg (Fin.val : Fin (n+m) → ℕ) eq
    simp [g] at e
    exact Fin.ext e
  have base (i : Fin n) (j : Fin m) (hj : j ≠ b) :
      S (f i) (g j) = (U*V) i j + (Pi.single a 1 : Fin n → ZMod 2) i * v j := by
    have q := congrFun (congrFun form i) j
    rw [cut_entry] at q
    simpa [vecMulVec_apply,hj] using q
  have larm (i : Fin n) (hi : i ≠ a) :
      boxCongr x y .before S (f i) y = S (f i) x := by
    have e := (swapMinus_rows ne (boxX x y .before * S)ᵀ (f i)).2
    rw [boxCongr,← transpose_apply (boxX x y .before * S * (boxX x y .before)ᵀ) y (f i),
      transpose_mul,transpose_transpose,e]
    exact box_frozen _ _ _ _ (injf.ne hi) (side_separate i b) _ _
  have rarm (j : Fin m) (hj : j ≠ b) :
      boxCongr x y .before S x (g j) = S x (g j) + S y (g j) := by
    rw [boxCongr,box_fixed_col _ _ _ _ (side_separate a j).symm (injg.ne hj)]
    exact (swapMinus_rows ne S _).1
  ext i j
  rw [cut_entry,← erase_mul, Matrix.add_apply,Matrix.add_apply,vecMulVec_apply,vecMulVec_apply]
  change boxCongr x y .before S (f i) (g j) = _
  by_cases hi : i = a <;> by_cases hj : j = b
  · subst i j
    rw [swapMinus_center _ _ ne S sym]
    simp [eraseColumn,l,r]
  · subst i
    rw [rarm j hj,base a j hj]
    simp [eraseColumn,l,r,hj,add_assoc]
  · subst j
    rw [larm i hi]
    simp [eraseColumn,l,r,hi]
  · rw [boxCongr_away _ _ _ _ _ _ (injf.ne hi) (side_separate i b)
        (side_separate a j).symm (injg.ne hj),base i j hj]
    simp [eraseColumn,l,r,hi,hj]
end LineReduction

/- Peel -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

def tailP (P : Rect n m) (k : ℕ) : Rect n m :=
  of fun i j => if k ≤ i.val then P i j else 0

def restCut (L : Square n) (P : Rect n m) (R : Square m) (k : ℕ) : Rect n m :=
  L * tailP P k * R

theorem rest_zero (L : Square n) (P : Rect n m) (R : Square m) :
    restCut L P R 0 = L * P * R := by
  have e : tailP P 0 = P := by ext; simp [tailP]
  rw [restCut,e]

theorem rest_done (L : Square n) (P : Rect n m) (R : Square m) :
    restCut L P R n = 0 := by
  have e : tailP P n = 0 := by ext i j; simp [tailP, i.isLt]
  rw [restCut,e,Matrix.mul_zero,Matrix.zero_mul]

theorem rest_support {L : Square n} {P : Rect n m} {R : Square m}
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P)
    (k : ℕ) (i : Fin n) (j : Fin m)
    (nz : restCut L P R k i j ≠ 0) : k ≤ i.val ∧ j.val + k < m := by
  unfold restCut at nz
  rw [Matrix.mul_apply] at nz
  obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨hm,hbj⟩ := mul_ne_zero_iff.mp hb
  rw [Matrix.mul_apply] at hm
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨hia,hab⟩ := mul_ne_zero_iff.mp ha
  have ai : a ≤ i := le_of_not_gt (fun h => hia (hl.2 _ _ h))
  have jb : j ≤ b := le_of_not_gt (fun h => hbj (hr.2 _ _ h))
  simp only [tailP, of_apply] at hab
  split at hab
  · have e := pivot_anti hp pack _ _ hab
    omega
  · contradiction

theorem peel_one (L : Square n) (P : Rect n m) (R : Square m)
    (hp : PartialPerm P) (a : Fin n) (b : Fin m) (nz : P a b ≠ 0) :
    restCut L P R a.val =
      vecMulVec (fun i => L i a) (fun j => R b j) + restCut L P R (a.val+1) := by
  have bit : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide
  have e : tailP P a.val = single a b 1 + tailP P (a.val+1) := by
    ext i j
    by_cases ia : i = a
    · subst i
      by_cases jb : j = b
      · subst j
        simp [tailP, bit _ nz]
      have z : P a j = 0 := by
        by_contra h
        exact jb (hp.1 _ _ _ h nz)
      simp [tailP, z, Ne.symm jb]
    have iff : a.val ≤ i.val ↔ a.val+1 ≤ i.val := by omega
    simp only [tailP, Matrix.add_apply, of_apply, Matrix.single_apply, Ne.symm ia, false_and, ite_false, zero_add, iff]
  rw [restCut, e, Matrix.mul_add, Matrix.add_mul, restCut]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [mul_single_apply_same, mul_one]
    rfl
  · intro k _ h
    rw [mul_single_apply_of_ne _ _ _ _ _ h L, zero_mul]
  · simp
end LineReduction

/- Fringe -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

inductive Fringe (n m : ℕ) : ℕ → Rect n m → Prop where
  | done (k : ℕ) : Fringe n m k 0
  | take {k : ℕ} {T : Rect n m} (a : Fin n) (b : Fin m)
      (ha : a.val = k) (hb : b.val + k + 1 = m)
      (u : Fin n → ZMod 2) (v : Fin m → ZMod 2)
      (hu : u a = 1) (hv : v b = 1)
      (left : ∀ i, i < a → u i = 0) (right : ∀ j, b < j → v j = 0)
      (more : Fringe n m (k+1) T) :
      Fringe n m k (vecMulVec u v + T)

theorem packed_fringe {L : Square n} {P : Rect n m} {R : Square m}
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P) :
    ∀ k, Fringe n m k (restCut L P R k) := by
  intro k
  by_cases h : ∃ i : Fin n, i.val = k ∧ ∃ j, P i j ≠ 0
  · obtain ⟨i,hi,j,hj⟩ := h
    have eq := pivot_anti hp pack i j hj
    rw [← hi, peel_one L P R hp i j hj]
    refine Fringe.take i j rfl (by omega) (fun r => L r i) (fun c => R j c)
      (hl.1 i) (hr.1 j) (fun r hri => hl.2 r i hri) (fun c hjc => hr.2 j c hjc) ?_
    exact packed_fringe hl hp hr pack (i.val+1)
  · have z : tailP P k = 0 := by
      ext i j
      simp only [tailP, of_apply, Matrix.zero_apply]
      split
      · next le =>
          by_contra nz
          rcases le.eq_or_lt with e | lt
          · exact h ⟨i,e.symm,j,nz⟩
          let r : Fin n := ⟨k,by omega⟩
          obtain ⟨s,hs,_⟩ := pack.1 i j nz r (Fin.lt_def.mpr lt)
          exact h ⟨r,rfl,s,hs⟩
      · rfl
    rw [restCut,z,Matrix.mul_zero,Matrix.zero_mul]
    exact .done k
termination_by k => n - k
decreasing_by omega

theorem fringe_suffices
    (boxes : ∀ n m : ℕ, m ≤ n → n ≤ m + 1 → 0 < n →
      ∀ S : Square (n+m), Sᵀ = S → Fringe n m 0 (cut n m S) →
      Ready S (2 * (n+1))) : CCC2Statement := by
  apply balanced_suffices
  intro n m hm hn pos S hs tri
  obtain ⟨L,P,R,hl,hp,hr,pack,e⟩ := tri
  apply boxes n m hm hn pos S hs
  rw [e, ← rest_zero]
  exact packed_fringe hl hp hr pack 0
end LineReduction

/- FringeStep -/
open Matrix
namespace LineReduction
variable {n m k : ℕ}

theorem Fringe.support {T : Rect n m} (h : Fringe n m k T)
    (i : Fin n) (j : Fin m) :
    i.val < k ∨ m ≤ j.val + k → T i j = 0 := by
  induction h with
  | done => simp
  | take a b ha hb u v hu hv left right more ih =>
    intro out
    rw [Matrix.add_apply, vecMulVec_apply, ih (by omega), add_zero]
    rcases out with l | r
    · rw [left i (by omega), zero_mul]
    · rw [right j (by omega), mul_zero]

def removePivot (T : Rect n m) (a : Fin n) (b : Fin m) : Rect n m :=
  T + vecMulVec (fun i => T i b) (fun j => T a j)

theorem fringe_remove {T : Rect n m} (h : Fringe n m k T)
    (a : Fin n) (b : Fin m) (ha : a.val = k) (hb : b.val+k+1 = m) :
    (T a b = 0 ∧ T = 0) ∨
      (T a b = 1 ∧ Fringe n m (k+1) (removePivot T a b)) := by
  cases h with
  | done => exact Or.inl ⟨rfl,rfl⟩
  | take x y hx hy u v hu hv left right more =>
    rename_i U
    have e : x = a := Fin.ext (hx.trans ha.symm)
    have f : y = b := Fin.ext (by omega)
    subst x y
    have l i : (vecMulVec u v + U) i b = u i := by
      rw [Matrix.add_apply, vecMulVec_apply, hv, mul_one, more.support i b (by omega), add_zero]
    have r j : (vecMulVec u v + U) a j = v j := by
      rw [Matrix.add_apply, vecMulVec_apply, hu, one_mul, more.support a j (by omega), add_zero]
    refine Or.inr ⟨(l a).trans hu, ?_⟩
    have eq : removePivot (vecMulVec u v + U) a b = U := by
      ext i j
      simp only [removePivot, Matrix.add_apply, vecMulVec_apply, l, r]
      rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    rwa [eq]

theorem Fringe.transport {T : Rect n m} (h : Fringe n m k T)
    {L : Square n} {R : Square m} (hl : UnitLower L) (hr : UnitLower R) :
    Fringe n m k (L * T * R) := by
  induction h with
  | done k => simpa using (Fringe.done (n:=n) (m:=m) k)
  | take a b ha hb u v hu hv left right more ih =>
    rw [Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul]
    refine Fringe.take a b ha hb (L *ᵥ u) (v ᵥ* R) ?_ ?_ ?_ ?_ ih
    · rw [mulVec, dotProduct, Finset.sum_eq_single a]
      · rw [hl.1, hu, one_mul]
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with h | h
        · rw [left j h,mul_zero]
        · rw [hl.2 _ _ h,zero_mul]
      · simp
    · rw [vecMul, dotProduct, Finset.sum_eq_single b]
      · rw [hr.1, hv, one_mul]
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with h | h
        · rw [hr.2 _ _ h,mul_zero]
        · rw [right j h,zero_mul]
      · simp
    · intro i hi
      rw [mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      rcases lt_or_ge i j with h | h
      · rw [hl.2 _ _ h,zero_mul]
      · rw [left j (h.trans_lt hi),mul_zero]
    · intro i hi
      rw [vecMul, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      rcases lt_or_ge j i with h | h
      · rw [hr.2 _ _ h,mul_zero]
      · rw [right j (hi.trans_le h),zero_mul]
end LineReduction

/- FringeCancel -/
open Matrix
namespace LineReduction
variable {k n m : ℕ}

private theorem unitLower_det (A : Square k) (unit : UnitLower A) : A.det = 1 := by
  classical
  have lower : A.IsLowerTriangular := fun i j hij => unit.2 _ _ hij
  rw [det_of_isLowerTriangular A lower]
  simp [unit.1]

theorem unitLower_mulVec_surjective (A : Square k) (unit : UnitLower A) :
    Function.Surjective A.mulVec := by
  have un : IsUnit A.det := unitLower_det A unit ▸ isUnit_one
  intro v
  refine ⟨A⁻¹ *ᵥ v, ?_⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ un, one_mulVec]

/-- Absorb the outside part of a one-column rank-one term into retained
triangular factors. Only the designated column in the right factor changes. -/
theorem cancel_left_edge_column_surj (U : Rect (k+n) k) (V : Rect k m)
    (w : Fin (k+n) → ZMod 2) (y : Fin m)
    (surj : Function.Surjective (U.submatrix (Fin.castAdd n) id).mulVec) :
    ∃ (coeff : Fin k → ZMod 2) (w' : Fin (k+n) → ZMod 2) (V' : Rect k m),
      w' = w + U *ᵥ coeff ∧
      V' = V + vecMulVec coeff (Pi.single y 1) ∧
      (∀ i : Fin k, w' (Fin.castAdd n i) = 0) ∧
      (∀ i j, j ≠ y → V' i j = V i j) ∧
      U*V + vecMulVec w (Pi.single y 1) = U*V' + vecMulVec w' (Pi.single y 1) := by
  obtain ⟨coeff, solved⟩ := surj (w ∘ Fin.castAdd n)
  let e : Fin m → ZMod 2 := Pi.single y 1
  refine ⟨coeff, w + U *ᵥ coeff, V + vecMulVec coeff e, rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    have at_i := congrFun solved i
    change (U *ᵥ coeff) (Fin.castAdd n i) = w (Fin.castAdd n i) at at_i
    simp [at_i, CharTwo.add_self_eq_zero]
  · intro i j hj
    simp [e,vecMulVec_apply,hj]
  · rw [Matrix.mul_add, mul_vecMulVec, add_vecMulVec]
    ext i j
    let x := (U * V) i j
    let a := vecMulVec w e i j
    let b := vecMulVec (U *ᵥ coeff) e i j
    change x + a = (x + b) + (a + b)
    calc
      x + a = x + (a + (b+b)) := by rw [CharTwo.add_self_eq_zero,add_zero]
      _ = _ := by ac_rfl

theorem cancel_left_edge_column (U : Rect (k+n) k) (V : Rect k m)
    (w : Fin (k+n) → ZMod 2) (y : Fin m)
    (unit : UnitLower (U.submatrix (Fin.castAdd n) id)) :
    ∃ (coeff : Fin k → ZMod 2) (w' : Fin (k+n) → ZMod 2) (V' : Rect k m),
      w' = w + U *ᵥ coeff ∧
      V' = V + vecMulVec coeff (Pi.single y 1) ∧
      (∀ i : Fin k, w' (Fin.castAdd n i) = 0) ∧
      (∀ i j, j ≠ y → V' i j = V i j) ∧
      U*V + vecMulVec w (Pi.single y 1) = U*V' + vecMulVec w' (Pi.single y 1) :=
  cancel_left_edge_column_surj U V w y (unitLower_mulVec_surjective _ unit)

theorem unitLower_vecMul_surjective (A : Square k) (unit : UnitLower A) :
    Function.Surjective (fun v => v ᵥ* A) := by
  have un : IsUnit A.det := unitLower_det A unit ▸ isUnit_one
  intro v
  refine ⟨v ᵥ* A⁻¹, ?_⟩
  change (v ᵥ* A⁻¹) ᵥ* A = v
  rw [vecMul_vecMul, nonsing_inv_mul _ un, vecMul_one]

/-- Absorb the outside part of a one-row rank-one term into retained
triangular factors. Only the designated row in the left factor changes. -/
theorem cancel_right_edge_row_surj {p : ℕ} (U : Rect p k) (V : Rect k (m+k))
    (w : Fin (m+k) → ZMod 2) (x : Fin p)
    (surj : Function.Surjective (V.submatrix id (Fin.natAdd m)).vecMul) :
    ∃ (coeff : Fin k → ZMod 2) (w' : Fin (m+k) → ZMod 2) (U' : Rect p k),
      w' = w + coeff ᵥ* V ∧
      U' = U + vecMulVec (Pi.single x 1) coeff ∧
      (∀ j : Fin k, w' (Fin.natAdd m j) = 0) ∧
      (∀ i j, i ≠ x → U' i j = U i j) ∧
      U*V + vecMulVec (Pi.single x 1) w = U'*V + vecMulVec (Pi.single x 1) w' := by
  obtain ⟨coeff, solved⟩ := surj (w ∘ Fin.natAdd m)
  let e : Fin p → ZMod 2 := Pi.single x 1
  refine ⟨coeff, w + coeff ᵥ* V, U + vecMulVec e coeff, rfl, rfl, ?_, ?_, ?_⟩
  · intro j
    have at_j := congrFun solved j
    change (coeff ᵥ* V) (Fin.natAdd m j) = w (Fin.natAdd m j) at at_j
    simp [at_j, CharTwo.add_self_eq_zero]
  · intro i j hi
    simp [e,vecMulVec_apply,hi]
  · rw [Matrix.add_mul, vecMulVec_mul, vecMulVec_add]
    ext i j
    let z := (U * V) i j
    let a := vecMulVec e w i j
    let b := vecMulVec e (coeff ᵥ* V) i j
    change z + a = (z + b) + (a + b)
    calc
      z + a = z + (a + (b+b)) := by rw [CharTwo.add_self_eq_zero,add_zero]
      _ = _ := by ac_rfl

theorem cancel_right_edge_row {p : ℕ} (U : Rect p k) (V : Rect k (m+k))
    (w : Fin (m+k) → ZMod 2) (x : Fin p)
    (unit : UnitLower (V.submatrix id (Fin.natAdd m))) :
    ∃ (coeff : Fin k → ZMod 2) (w' : Fin (m+k) → ZMod 2) (U' : Rect p k),
      w' = w + coeff ᵥ* V ∧
      U' = U + vecMulVec (Pi.single x 1) coeff ∧
      (∀ j : Fin k, w' (Fin.natAdd m j) = 0) ∧
      (∀ i j, i ≠ x → U' i j = U i j) ∧
      U*V + vecMulVec (Pi.single x 1) w = U'*V + vecMulVec (Pi.single x 1) w' :=
  cancel_right_edge_row_surj U V w x (unitLower_vecMul_surjective _ unit)

theorem left_rewrite_preserves_suffix {p : ℕ} (V V' : Rect k (p+k)) (y : Fin (p+k))
    (hy : y.val < p) (keep : ∀ i j, j ≠ y → V' i j = V i j) :
    V'.submatrix id (Fin.natAdd p) = V.submatrix id (Fin.natAdd p) := by
  ext i j
  exact keep i (Fin.natAdd p j) (by
    intro h
    have eq := congrArg Fin.val h
    simp at eq
    omega)

theorem right_rewrite_preserves_prefix (U U' : Rect (k+n) k) (x : Fin (k+n))
    (hx : k ≤ x.val) (keep : ∀ i j, i ≠ x → U' i j = U i j) :
    U'.submatrix (Fin.castAdd n) id = U.submatrix (Fin.castAdd n) id := by
  ext i j
  exact keep (Fin.castAdd n i) j (by
    intro h
    have eq := congrArg Fin.val h
    simp at eq
    omega)

end LineReduction

/- CancelArms -/
open Matrix
namespace LineReduction
variable {k n m : ℕ}

/-- Absorb both outer portions of the cross-cut border terms while
retaining both triangular pivot blocks. -/
theorem cancel_cross_arms (U : Rect (k+n) k) (V : Rect k (m+k))
    (w : Fin (k+n) → ZMod 2) (v : Fin (m+k) → ZMod 2)
    (x : Fin (k+n)) (y : Fin (m+k)) (hx : k ≤ x.val) (hy : y.val < m)
    (ul : UnitLower (U.submatrix (Fin.castAdd n) id))
    (vr : UnitLower (V.submatrix id (Fin.natAdd m))) :
    ∃ (U' : Rect (k+n) k) (V' : Rect k (m+k))
      (w' : Fin (k+n) → ZMod 2) (v' : Fin (m+k) → ZMod 2),
      U'.submatrix (Fin.castAdd n) id = U.submatrix (Fin.castAdd n) id ∧
      V'.submatrix id (Fin.natAdd m) = V.submatrix id (Fin.natAdd m) ∧
      (∀ i : Fin k, w' (Fin.castAdd n i) = 0) ∧
      (∀ j : Fin k, v' (Fin.natAdd m j) = 0) ∧
      U*V + vecMulVec w (Pi.single y 1) + vecMulVec (Pi.single x 1) v =
        U'*V' + vecMulVec w' (Pi.single y 1) + vecMulVec (Pi.single x 1) v' := by
  obtain ⟨_,w',V',_,_,w0,keepV,e⟩ := cancel_left_edge_column U V w y ul
  have vkeep := left_rewrite_preserves_suffix V V' y hy keepV
  obtain ⟨_,v',U',_,_,v0,keepU,f⟩ := cancel_right_edge_row U V' v x (by rwa [vkeep])
  refine ⟨U',V',w',v',right_rewrite_preserves_prefix U U' x hx keepU,vkeep,w0,v0,?_⟩
  rw [e,add_right_comm, f,add_right_comm]
end LineReduction

/- InwardFactors -/
open Matrix
namespace LineReduction
variable {k n m N M : ℕ}

/-- Retain only the outermost (k) rows of a packed partial permutation. -/
def inwardFrontP (k : ℕ) (P : Rect N M) : Rect N M :=
  of fun i j => if i.val < k then P i j else 0

def inwardU (L : Square (k+n)) : Rect (k+n) k :=
  L.submatrix id (Fin.castAdd n)

def inwardV (R : Square (m+k)) : Rect k (m+k) :=
  R.submatrix (fun i => Fin.natAdd m (Fin.rev i)) id

theorem inward_left (L : Square (k+n)) (hL : UnitLower L) :
    UnitLower ((inwardU L).submatrix (Fin.castAdd n) id) := by
  constructor
  · intro i
    exact hL.1 _
  · intro i j h
    exact hL.2 _ _ h

theorem inward_right (R : Square (m+k)) (hR : UnitLower R) :
    UnitLower ((inwardV R).submatrix Fin.rev (Fin.natAdd m)) := by
  have eq : (inwardV R).submatrix Fin.rev (Fin.natAdd m) =
      R.submatrix (Fin.natAdd m) (Fin.natAdd m) := by
    ext i j
    simp [inwardV, submatrix_apply]
  rw [eq]
  exact ⟨fun _ => hR.1 _, fun i j h => hR.2 _ _ (by change m+i.val < m+j.val; omega)⟩

theorem inward_factors (L : Square (k+n)) (P : Rect (k+n) (m+k)) (R : Square (m+k))
    (hL : UnitLower L) (hR : UnitLower R)
    (hp : PartialPerm P)
    (live : ∀ i : Fin k, P (Fin.castAdd n i) (Fin.natAdd m i.rev) ≠ 0) :
    L * inwardFrontP k P * R = inwardU L * inwardV R ∧
      UnitLower ((inwardU L).submatrix (Fin.castAdd n) id) ∧
      UnitLower ((inwardV R).submatrix Fin.rev (Fin.natAdd m)) := by
  refine ⟨?_,inward_left L hL,inward_right R hR⟩
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.mul_apply, inwardU, inwardV, submatrix_apply]
  rw [Fin.sum_univ_add]
  have z : ∀ b : Fin n, ∑ x : Fin (m+k), inwardFrontP k P (Fin.natAdd k b) x * R x j = 0 := by
    intro b
    apply Finset.sum_eq_zero
    intro x _
    simp [inwardFrontP, show ¬ k + b.val < k by omega]
  simp only [z, mul_zero, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [Finset.sum_eq_single (Fin.natAdd m b.rev)]
  · have bit : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    simp [inwardFrontP, b.isLt, bit _ (live b)]
  · intro x _ hx
    have hzero : P (Fin.castAdd n b) x = 0 := by
      by_contra hne
      exact hx (hp.1 _ _ _ hne (live b))
    simp [inwardFrontP, hzero]
  · simp

theorem packed_inward_live {P : Rect (k+n) (m+k)}
    (hp : PartialPerm P) (packed : Packed P)
    (live : ∀ i : Fin k, ∃ j, P (Fin.castAdd n i) j ≠ 0) :
    ∀ i : Fin k, P (Fin.castAdd n i) (Fin.natAdd m i.rev) ≠ 0 := by
  intro i
  obtain ⟨j,hj⟩ := live i
  have anti := pivot_anti hp packed _ _ hj
  have eq : j = Fin.natAdd m i.rev := by
    apply Fin.ext
    have it := i.isLt
    simp [Fin.val_rev]
    simp at anti
    omega
  rwa [← eq]

theorem rev_rows_vecMul_surjective (B : Square k)
    (hB : UnitLower (B.submatrix Fin.rev id)) :
    Function.Surjective B.vecMul := by
  intro v
  obtain ⟨z,hz⟩ := unitLower_vecMul_surjective _ hB v
  refine ⟨z ∘ Fin.rev,?_⟩
  ext i
  rw [← congrFun hz i]
  simp only [vecMul,dotProduct,Function.comp_apply,submatrix_apply]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun j => by simp)

theorem inward_right_surjective (V : Rect k (m+k))
    (hV : UnitLower (V.submatrix Fin.rev (Fin.natAdd m))) :
    Function.Surjective (V.submatrix id (Fin.natAdd m)).vecMul :=
  rev_rows_vecMul_surjective _ hV

end LineReduction

/- InwardCancel -/
open Matrix
namespace LineReduction
variable {k n m : ℕ}

/-- Simultaneously move both border terms away from the retained outer pivots.
The only invertibility requirements are the two indicated vector-system
surjectivities. The two pivot blocks are preserved entrywise. -/
theorem cancel_cross_arms_surj (U : Rect (k+n) k) (V : Rect k (m+k))
    (w : Fin (k+n) → ZMod 2) (v : Fin (m+k) → ZMod 2)
    (x : Fin (k+n)) (y : Fin (m+k)) (hx : k ≤ x.val) (hy : y.val < m)
    (ul : Function.Surjective (U.submatrix (Fin.castAdd n) id).mulVec)
    (vr : Function.Surjective (V.submatrix id (Fin.natAdd m)).vecMul) :
    ∃ (U' : Rect (k+n) k) (V' : Rect k (m+k))
      (w' : Fin (k+n) → ZMod 2) (v' : Fin (m+k) → ZMod 2),
      U'.submatrix (Fin.castAdd n) id = U.submatrix (Fin.castAdd n) id ∧
      V'.submatrix id (Fin.natAdd m) = V.submatrix id (Fin.natAdd m) ∧
      (∀ i : Fin k, w' (Fin.castAdd n i) = 0) ∧
      (∀ j : Fin k, v' (Fin.natAdd m j) = 0) ∧
      U*V + vecMulVec w (Pi.single y 1) + vecMulVec (Pi.single x 1) v =
        U'*V' + vecMulVec w' (Pi.single y 1) + vecMulVec (Pi.single x 1) v' := by
  obtain ⟨_,w',V',_,_,w0,keepV,e⟩ := cancel_left_edge_column_surj U V w y ul
  have vkeep := left_rewrite_preserves_suffix V V' y hy keepV
  obtain ⟨_,v',U',_,_,v0,keepU,f⟩ := cancel_right_edge_row_surj U V' v x (by rwa [vkeep])
  refine ⟨U',V',w',v',right_rewrite_preserves_prefix U U' x hx keepU,vkeep,w0,v0,?_⟩
  rw [e,add_right_comm, f,add_right_comm]

theorem cancel_inward_arms (U : Rect (k+n) k) (V : Rect k (m+k))
    (w : Fin (k+n) → ZMod 2) (v : Fin (m+k) → ZMod 2)
    (x : Fin (k+n)) (y : Fin (m+k)) (hx : k ≤ x.val) (hy : y.val < m)
    (ul : UnitLower (U.submatrix (Fin.castAdd n) id))
    (vr : UnitLower (V.submatrix Fin.rev (Fin.natAdd m))) :
    ∃ (U' : Rect (k+n) k) (V' : Rect k (m+k))
      (w' : Fin (k+n) → ZMod 2) (v' : Fin (m+k) → ZMod 2),
      U'.submatrix (Fin.castAdd n) id = U.submatrix (Fin.castAdd n) id ∧
      V'.submatrix id (Fin.natAdd m) = V.submatrix id (Fin.natAdd m) ∧
      (∀ i : Fin k, w' (Fin.castAdd n i) = 0) ∧
      (∀ j : Fin k, v' (Fin.natAdd m j) = 0) ∧
      U*V + vecMulVec w (Pi.single y 1) + vecMulVec (Pi.single x 1) v =
        U'*V' + vecMulVec w' (Pi.single y 1) + vecMulVec (Pi.single x 1) v' :=
  cancel_cross_arms_surj U V w v x y hx hy
    (unitLower_mulVec_surjective _ ul) (inward_right_surjective V vr)

end LineReduction

/- TransferAbsorb -/
open Matrix
namespace LineReduction
variable {n m k : ℕ}

/-- Once the two inner terms are concentrated against the two boundary
wires, transfer across the central box and absorb the two exterior arms
without changing either retained pivot block. -/
theorem transfer_absorb (S : Square ((k+n)+(m+k))) (sym : Sᵀ = S)
    (a : Fin (k+n)) (b : Fin (m+k)) (ha : k ≤ a.val) (hb : b.val < m)
    (U : Rect (k+n) k) (V : Rect k (m+k))
    (w : Fin (k+n) → ZMod 2) (v : Fin (m+k) → ZMod 2)
    (ul : UnitLower (U.submatrix (Fin.castAdd n) id))
    (vr : UnitLower (V.submatrix Fin.rev (Fin.natAdd m)))
    (form : cut (k+n) (m+k) S = U*V + vecMulVec w (Pi.single b 1) + vecMulVec (Pi.single a 1) v) :
    ∃ (U' : Rect (k+n) k) (V' : Rect k (m+k))
      (w' : Fin (k+n) → ZMod 2) (v' : Fin (m+k) → ZMod 2),
      U'.submatrix (Fin.castAdd n) id = U.submatrix (Fin.castAdd n) id ∧
      V'.submatrix id (Fin.natAdd m) = V.submatrix id (Fin.natAdd m) ∧
      (∀ i : Fin k, w' (Fin.castAdd n i) = 0) ∧
      (∀ j : Fin k, v' (Fin.natAdd m j) = 0) ∧
      cut (k+n) (m+k) (boxCongr (Fin.castAdd (m+k) a) (Fin.natAdd (k+n) b) .before S) =
        U'*V' + vecMulVec w' (Pi.single b 1) + vecMulVec (Pi.single a 1) v' := by
  obtain ⟨l,r,cut_eq,_,_,_⟩ := center_transfer S sym a b U V w v form
  have keep : (eraseColumn V b).submatrix id (Fin.natAdd m) = V.submatrix id (Fin.natAdd m) :=
    left_rewrite_preserves_suffix V (eraseColumn V b) b hb (fun i j e => by simp [eraseColumn,e])
  have kept_rev : (eraseColumn V b).submatrix Fin.rev (Fin.natAdd m) =
      V.submatrix Fin.rev (Fin.natAdd m) := by
    ext i j
    exact congrFun (congrFun keep i.rev) j
  obtain ⟨U',V',w',v',hu,hv,h0,h1,eq⟩ :=
    cancel_inward_arms U (eraseColumn V b) l r a b ha hb ul (kept_rev.symm ▸ vr)
  exact ⟨U',V',w',v',hu,hv.trans keep,h0,h1,cut_eq.trans eq⟩
end LineReduction

/- ConcentrateTwo -/
open Matrix
namespace LineReduction
variable {k n m d : ℕ}

theorem retain_left (A : Square (k+n)) (U : Rect (k+n) k)
    (fixed : ∀ i : Fin k, ∀ j, A (Fin.castAdd n i) j = (1 : Square (k+n)) (Fin.castAdd n i) j) :
    (A*U).submatrix (Fin.castAdd n) id = U.submatrix (Fin.castAdd n) id := by
  ext i j
  change (A*U) (Fin.castAdd n i) j = _
  rw [Matrix.mul_apply]
  simp [fixed,Matrix.one_apply]

theorem retain_right (B : Square (m+k)) (V : Rect k (m+k))
    (fixed : ∀ j : Fin k, ∀ i, B i (Fin.natAdd m j) = (1 : Square (m+k)) i (Fin.natAdd m j)) :
    (V*B).submatrix Fin.rev (Fin.natAdd m) = V.submatrix Fin.rev (Fin.natAdd m) := by
  ext i j
  change (V*B) i.rev (Fin.natAdd m j) = _
  rw [Matrix.mul_apply]
  simp [fixed,Matrix.one_apply,Finset.sum_ite_eq']

/-- The two innermost outer products can be converted into border terms
by concentrating one vector of each product. The retained factors keep
both exterior triangular blocks. -/
theorem concentrate_two
    (S : Square ((k+n)+(m+k))) (sym : Sᵀ = S)
    (U : Rect (k+n) k) (V : Rect k (m+k))
    (u₁ u₂ : Fin (k+n) → ZMod 2) (v₁ v₂ : Fin (m+k) → ZMod 2)
    (a : Fin (k+n)) (b : Fin (m+k))
    (A : Square (k+n)) (B : Square (m+k))
    (sa : Sweep (k+n) A d) (sb : Sweep (m+k) B d)
    (left : A *ᵥ u₁ = Pi.single a 1)
    (right : v₂ ᵥ* reverseTranspose B = Pi.single b 1)
    (fixedA : ∀ i : Fin k, ∀ j, A (Fin.castAdd n i) j = (1 : Square (k+n)) (Fin.castAdd n i) j)
    (fixedB : ∀ j : Fin k, ∀ i, reverseTranspose B i (Fin.natAdd m j) = (1 : Square (m+k)) i (Fin.natAdd m j))
    (form : cut (k+n) (m+k) S = U*V + vecMulVec u₁ v₁ + vecMulVec u₂ v₂) :
    ∃ T : Square ((k+n)+(m+k)), Tᵀ = T ∧
      (A*U).submatrix (Fin.castAdd n) id = U.submatrix (Fin.castAdd n) id ∧
      (V*reverseTranspose B).submatrix Fin.rev (Fin.natAdd m) = V.submatrix Fin.rev (Fin.natAdd m) ∧
      cut (k+n) (m+k) T = (A*U) * (V*reverseTranspose B) +
        vecMulVec (A *ᵥ u₂) (Pi.single b 1) +
        vecMulVec (Pi.single a 1) (v₁ ᵥ* reverseTranspose B) ∧
      ∀ t, Ready T t → Ready S (t+d) := by
  obtain ⟨T,st,cut_eq,back⟩ := sweep_cut sa sb S sym
  refine ⟨T,st,retain_left A U fixedA,retain_right _ _ fixedB,?_,back⟩
  rw [cut_eq,form]
  simp only [Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul,left,right,Matrix.mul_assoc]
  ac_rfl
end LineReduction

/- InwardPeel -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

def frontCut (L : Square n) (P : Rect n m) (R : Square m) (k : ℕ) : Rect n m :=
  L * inwardFrontP k P * R

theorem front_tail (L : Square n) (P : Rect n m) (R : Square m) (k : ℕ) :
    L * P * R = frontCut L P R k + restCut L P R k := by
  have h : P = inwardFrontP k P + tailP P k := by
    ext i j
    by_cases e : i.val < k
    · simp [inwardFrontP, tailP, e, Nat.not_le_of_lt e]
    · simp [inwardFrontP, tailP, e, Nat.le_of_not_gt e]
  calc
    L * P * R = L * (inwardFrontP k P + tailP P k) * R := by rw [← h]
    _ = _ := by simp only [frontCut,restCut,Matrix.mul_add,Matrix.add_mul]

theorem front_partial {P : Rect n m} (hp : PartialPerm P) (k : ℕ) :
    PartialPerm (inwardFrontP k P) := by
  have h (i j) (nz : inwardFrontP k P i j ≠ 0) : P i j ≠ 0 ∧ i.val < k := by
    by_cases he : i.val < k
    · simpa [inwardFrontP,he] using show P i j ≠ 0 ∧ i.val < k from ⟨by simpa [inwardFrontP,he] using nz, he⟩
    · exact (nz (by simp [inwardFrontP,he])).elim
  exact ⟨fun i j l a b => hp.1 i j l (h i j a).1 (h i l b).1,
    fun j i l a b => hp.2 j i l (h i j a).1 (h l j b).1⟩

theorem front_packed {P : Rect n m} (hp : PartialPerm P) (pack : Packed P) (k : ℕ) :
    Packed (inwardFrontP k P) := by
  have h (i j) (nz : inwardFrontP k P i j ≠ 0) : P i j ≠ 0 ∧ i.val < k := by
    by_cases he : i.val < k
    · exact ⟨by simpa [inwardFrontP,he] using nz,he⟩
    · exact (nz (by simp [inwardFrontP,he])).elim
  constructor
  · intro i j nz a lt
    obtain ⟨s, hs, gt⟩ := pack.1 i j (h i j nz).1 a lt
    exact ⟨s,by simpa [inwardFrontP,show a.val < k by have q := (h i j nz).2; omega] using hs,gt⟩
  · intro i j nz t lt
    obtain ⟨a, ha⟩ := pack.2 i j (h i j nz).1 t lt
    have x := pivot_anti hp pack i j (h i j nz).1
    have y := pivot_anti hp pack a t ha
    have ai : a < i := by omega
    exact ⟨a,by simpa [inwardFrontP,show a.val < k by have q := (h i j nz).2; omega] using ha⟩

theorem inward_two (L : Square n) (P : Rect n m) (R : Square m)
    (hp : PartialPerm P) (pack : Packed P)
    (a : Fin n) (b : Fin m) (nz : P a b ≠ 0) (pos : 0 < a.val)
    (last : ∀ i j, P i j ≠ 0 → i.val ≤ a.val) :
    ∃ (c : Fin n) (d : Fin m), c.val+1 = a.val ∧ b.val+1 = d.val ∧
      P c d ≠ 0 ∧
      L * P * R = frontCut L P R c.val +
        vecMulVec (fun i => L i c) (fun j => R d j) +
        vecMulVec (fun i => L i a) (fun j => R b j) := by
  let c : Fin n := ⟨a.val-1,by omega⟩
  have ca : c.val+1 = a.val := by change a.val-1+1 = a.val; omega
  have lt : c < a := by omega
  obtain ⟨d,hd,_⟩ := pack.1 a b nz c lt
  have pa := pivot_anti hp pack a b nz
  have pc := pivot_anti hp pack c d hd
  have z : restCut L P R (a.val+1) = 0 := by
    have tail : tailP P (a.val+1) = 0 := by
      ext i j
      simp only [tailP,of_apply,Matrix.zero_apply]
      split
      · by_contra ne
        have he := last i j ne
        omega
      · rfl
    simp [restCut,tail]
  refine ⟨c,d,ca,by omega,hd,?_⟩
  rw [front_tail L P R c.val,peel_one L P R hp c d hd,ca,peel_one L P R hp a b nz,z,add_zero,add_assoc]
end LineReduction

/- InwardInput -/
open Matrix
namespace LineReduction
variable {k n m : ℕ}

/-- Data supplied by the two innermost pivots to the two joining
staircases. The second vector on the right is read in reflected order. -/
theorem inward_input (L : Square (k+n)) (P : Rect (k+n) (m+k)) (R : Square (m+k))
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P)
    (a : Fin (k+n)) (b : Fin (m+k)) (ha : a.val = k+1) (nz : P a b ≠ 0)
    (last : ∀ i j, P i j ≠ 0 → i.val ≤ k+1) :
    ∃ (u₁ u₂ : Fin (k+n) → ZMod 2) (v₁ v₂ : Fin (m+k) → ZMod 2),
      (∀ i, i.val < k → u₁ i = 0) ∧
      (∀ i, i.val = k → u₁ i = 1) ∧
      (∀ j : Fin (m+k), j.val < k+1 → v₂ j.rev = 0) ∧
      (∀ j : Fin (m+k), j.val = k+1 → v₂ j.rev = 1) ∧
      (∀ i : Fin k, P (Fin.castAdd n i) (Fin.natAdd m i.rev) ≠ 0) ∧
      L * P * R = inwardU L * inwardV R + vecMulVec u₁ v₁ + vecMulVec u₂ v₂ := by
  obtain ⟨c,d,ca,_,_,eq⟩ := inward_two L P R hp pack a b nz (by omega)
    (fun i j ij => ha ▸ last i j ij)
  have rev : b.rev.val = k+1 := by
    have e := pivot_anti hp pack a b nz
    simp only [Fin.val_rev]
    omega
  have ck : c.val = k := by omega
  have live : ∀ i : Fin k, P (Fin.castAdd n i) (Fin.natAdd m i.rev) ≠ 0 := by
    apply packed_inward_live hp pack
    intro i
    obtain ⟨j,hj,_⟩ := pack.1 a b nz (Fin.castAdd n i) (by
      change i.val < a.val
      omega)
    exact ⟨j,hj⟩
  refine ⟨fun i => L i c,fun i => L i a,fun j => R d j,fun j => R b j,
    fun i hi => hl.2 _ _ (by omega),fun i hi => ?_,
    fun j hj => hr.2 _ _ (by
      apply Fin.rev_lt_rev.mp
      rw [Fin.rev_rev]
      omega),fun j hj => ?_,live,?_⟩
  · have h : i = c := Fin.ext (hi.trans ck.symm)
    exact h.symm ▸ hl.1 c
  · have h : j = b.rev := Fin.ext (hj.trans rev.symm)
    change R b j.rev = 1
    rw [h,Fin.rev_rev,hr.1]
  · rw [eq]
    change L * inwardFrontP c.val P * R + _ + _ = _
    rw [ck,(inward_factors L P R hl hr hp live).1]
end LineReduction

/- JoinCarry -/
open Matrix
namespace LineReduction
variable {k n m : ℕ}

theorem reverseTranspose_vecMul (B : Square m) (v : Fin m → ZMod 2) (j : Fin m) :
    (v ᵥ* reverseTranspose B) j = (B *ᵥ (v ∘ Fin.rev)) j.rev := by
  rw [vecMul, mulVec, dotProduct, dotProduct]
  apply Fintype.sum_equiv Fin.revPerm
  intro x
  simp [mul_comm]

/-- Concentrate the left vector of the next-to-inner term and the right vector
of the innermost term simultaneously, without changing the exterior blocks. -/
theorem join_carry
    (hn : 0 < n) (hm : 2 ≤ m)
    (S : Square ((k+n)+(m+k))) (sym : Sᵀ = S)
    (U : Rect (k+n) k) (V : Rect k (m+k))
    (u₁ u₂ : Fin (k+n) → ZMod 2) (v₁ v₂ : Fin (m+k) → ZMod 2)
    (lu0 : ∀ i : Fin (k+n), i.val < k → u₁ i = 0) (lu1 : ∀ i : Fin (k+n), i.val = k → u₁ i = 1)
    (rv0 : ∀ j : Fin (m+k), j.val < k+1 → v₂ j.rev = 0) (rv1 : ∀ j : Fin (m+k), j.val = k+1 → v₂ j.rev = 1)
    (form : cut (k+n) (m+k) S = U*V + vecMulVec u₁ v₁ + vecMulVec u₂ v₂) :
    ∃ (T : Square ((k+n)+(m+k))) (U' : Rect (k+n) k) (V' : Rect k (m+k))
      (u : Fin (k+n) → ZMod 2) (v : Fin (m+k) → ZMod 2),
      Tᵀ = T ∧
      U'.submatrix (Fin.castAdd n) id = U.submatrix (Fin.castAdd n) id ∧
      V'.submatrix Fin.rev (Fin.natAdd m) = V.submatrix Fin.rev (Fin.natAdd m) ∧
      cut (k+n) (m+k) T = U' * V' + vecMulVec u (Pi.single (⟨0,by omega⟩ : Fin (m+k)) 1) +
        vecMulVec (Pi.single (⟨k+n-1,by omega⟩ : Fin (k+n)) 1) v ∧
      ∀ t, Ready T t → Ready S (t+2*max (n-1) (m-2)) := by
  obtain ⟨A,sa,L,fa⟩ := tail_carry_at k (by omega) u₁ (lu1 _ rfl) lu0
  obtain ⟨B,sb,R,fb⟩ := tail_carry_at (k+1) (by omega) (v₂ ∘ Fin.rev) (rv1 _ rfl) rv0
  have right : v₂ ᵥ* reverseTranspose B = Pi.single (⟨0,by omega⟩ : Fin (m+k)) 1 := by
    funext j
    rw [reverseTranspose_vecMul,R]
    have e : j.rev = (⟨m+k-1,by omega⟩ : Fin (m+k)) ↔ j = (⟨0,by omega⟩ : Fin (m+k)) := by
      rw [← Fin.rev_injective.eq_iff (a := j.rev) (b := (⟨m+k-1,by omega⟩ : Fin (m+k))),Fin.rev_rev]
      have h : (⟨m+k-1,by omega⟩ : Fin (m+k)).rev = (⟨0,by omega⟩ : Fin (m+k)) := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      rw [h]
    simp [Pi.single_apply,e]
  have fixedA (i : Fin k) (j : Fin (k+n)) :
      A (Fin.castAdd n i) j = (1 : Square (k+n)) (Fin.castAdd n i) j :=
    fa _ _ i.isLt
  have fixedB (j : Fin k) (i : Fin (m+k)) :
      reverseTranspose B i (Fin.natAdd m j) = (1 : Square (m+k)) i (Fin.natAdd m j) := by
    have hj : (Fin.natAdd m j).rev.val < k+1 := by
      simp only [Fin.val_rev,Fin.val_natAdd]
      omega
    rw [reverseTranspose_apply,fb _ _ hj]
    exact (congrFun (congrFun (reverseTranspose_one (m+k)) i) (Fin.natAdd m j))
  have ad : 2*(k+n-1-k) ≤ 2*max (n-1) (m-2) := by omega
  have bd : 2*(m+k-1-(k+1)) ≤ 2*max (n-1) (m-2) := by omega
  obtain ⟨T,st,retL,retR,terms,back⟩ := concentrate_two S sym U V u₁ u₂ v₁ v₂ _ ⟨0,by omega⟩ A B
    (sa.pad ad) (sb.pad bd) L right fixedA fixedB form
  exact ⟨T,A*U,V*reverseTranspose B,A *ᵥ u₂,v₁ ᵥ* reverseTranspose B,st,retL,retR,terms,back⟩

/-- Apply the joining sweeps directly to a packed factorization whose last
pivot is the second of the two terms being removed. -/
theorem join_carry_inward_input
    (hn : 0 < n) (hm : 2 ≤ m)
    (S : Square ((k+n)+(m+k))) (sym : Sᵀ = S)
    (L : Square (k+n)) (P : Rect (k+n) (m+k)) (R : Square (m+k))
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P)
    (a : Fin (k+n)) (b : Fin (m+k)) (ha : a.val = k+1) (nz : P a b ≠ 0)
    (last : ∀ i j, P i j ≠ 0 → i.val ≤ k+1)
    (form : cut (k+n) (m+k) S = L * P * R) :
    ∃ (T : Square ((k+n)+(m+k))) (U' : Rect (k+n) k) (V' : Rect k (m+k))
      (u : Fin (k+n) → ZMod 2) (v : Fin (m+k) → ZMod 2),
      Tᵀ = T ∧ UnitLower (U'.submatrix (Fin.castAdd n) id) ∧
      UnitLower (V'.submatrix Fin.rev (Fin.natAdd m)) ∧
      cut (k+n) (m+k) T = U' * V' + vecMulVec u (Pi.single (⟨0,by omega⟩ : Fin (m+k)) 1) +
        vecMulVec (Pi.single (⟨k+n-1,by omega⟩ : Fin (k+n)) 1) v ∧
      ∀ t, Ready T t → Ready S (t+2*max (n-1) (m-2)) := by
  obtain ⟨u₁,u₂,v₁,v₂,lu0,lu1,rv0,rv1,_,cut_eq⟩ :=
    inward_input L P R hl hp hr pack a b ha nz last
  obtain ⟨T,U',V',u,v,hs,keepU,keepV,terms,back⟩ :=
    join_carry hn hm S sym (inwardU L) (inwardV R) u₁ u₂ v₁ v₂
      lu0 lu1 rv0 rv1 (form.trans cut_eq)
  exact ⟨T,U',V',u,v,hs,keepU.symm ▸ inward_left L hl,keepV.symm ▸ inward_right R hr,terms,back⟩

end LineReduction

/- TailPhase -/
open Matrix
namespace LineReduction
theorem WindowStair.phase_word {p N k : ℕ} {A : Square N} (path : WindowStair p N k A)
    (v : Fin N → ZMod 2) (clock : ℕ → ℕ) :
    ∃ (E : Square N) (bs : List (PlannedBox N)),
      bs.length = k ∧
      (∀ (j : Nat) (h : j < bs.length), (bs[j]).a.val = p+j ∧
        (bs[j]).b.val = p+j+1 ∧ (bs[j]).time = clock j) ∧
      (∀ S : Square N, execute BoxOp.action (bs.flatMap PlannedBox.ops) (A * S * Aᵀ + E) = S) ∧
      wordMatrix (bs.flatMap PlannedBox.ops) * A = 1 ∧
      Eᵀ = E ∧
      (∀ i j : Fin N, i.val < p ∨ p+k < i.val → E i j = 0) ∧
      ∀ a i : Fin N, a.val = p+k → p ≤ i.val → i.val < p+k → E a i = v i := by
  induction path with
  | start =>
    refine ⟨0,[],rfl,by simp,by simp [execute],by simp [wordMatrix],by simp,by simp,by intro a i ha lp rp; omega⟩
  | @step k A path a b lo hi box ih =>
    obtain ⟨E,bs,len,loc,back,inv,sym,out,control⟩ := ih
    let B := boxX a b box
    let U := B * E * Bᵀ
    let x := v a - U b a
    let gateBox : PlannedBox N := ⟨clock k, a, b, x, box⟩
    have adj : lineAdjacent a b := Or.inl (by omega)
    have corr : correction a b x box = boxCorrection a b x := by
      cases box <;> first | rfl | exact boxCorrection_symm b a x
    refine ⟨U + boxCorrection a b x,bs++[gateBox],by simp [len],?_,?_,?_,?_,?_,?_⟩
    · intro j hj
      by_cases h : j < bs.length
      · rw [List.getElem_append_left h]
        exact loc j h
      · have eq : j = bs.length := by simp at hj; omega
        subst j
        simp [len,gateBox,lo,hi]
    · intro S
      have e : (B * A) * S * (B * A)ᵀ + (U + boxCorrection a b x) =
          B * (A * S * Aᵀ + E) * Bᵀ + correction a b x box := by
        rw [corr]
        simp [U,transpose_mul,Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul,add_assoc]
      rw [e,List.flatMap_append,execute_append]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      change execute BoxOp.action (bs.flatMap PlannedBox.ops)
        (execute BoxOp.action (inverseBox (3*clock k) a b x box) _) = S
      rw [inverse_box_action _ _ _ adj,back]
    · rw [List.flatMap_append,wordMatrix_append]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      change wordMatrix (bs.flatMap PlannedBox.ops) *
        wordMatrix (inverseBox (3*clock k) a b x box) * (boxX a b box * A) = 1
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (wordMatrix (inverseBox _ _ _ _ _)),
        inverseBox_matrix_mul _ _ _ adj, Matrix.one_mul,inv]
    · simp [U, transpose_mul, sym, boxCorrection_transpose, Matrix.mul_assoc]
    · intro i j hi'
      have ia : i ≠ a := by omega
      have ib : i ≠ b := by omega
      have z : (B * E) i = 0 := by
        funext r
        exact (box_frozen a b E i ia ib r box).trans (out i r (by omega))
      have zu : U i j = 0 := by
        unfold U
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro r _
        rw [show (B * E) i r = 0 from congrFun z r, zero_mul]
      simp [zu, boxCorrection, ia.symm, ib.symm]
    · intro r i er low ei
      have rb : r = b := by omega
      subst r
      by_cases e : i = a
      · subst i
        have ne : a ≠ b := by omega
        simp [boxCorrection, ne, ne.symm, x]
      have ib : i ≠ b := by omega
      have ze : ∀ j, E b j = 0 := fun j => out b j (by omega)
      have u : U b i = v i := by
        unfold U B
        rw [box_fixed_col _ _ _ _ e ib, box_row _ _ (by omega) E ze, control a i lo low (by omega)]
      simp [u, boxCorrection, Ne.symm e, ib.symm]

end LineReduction

/- BoundedPhase -/
open Matrix
namespace LineReduction

/-- The phase correction for a fixed tail staircase can set its entire
exposed column. The diagonal entry is supplied by one free local phase. -/
theorem WindowStair.phase_column {p N k : ℕ} {A : Square N}
    (path : WindowStair p N k A) (a : Fin N) (ha : a.val = p+k)
    (v : Fin N → ZMod 2) (zero : ∀ i : Fin N, i.val < p ∨ p+k < i.val → v i = 0)
    (clock : ℕ → ℕ) (when : ℕ) :
    ∃ (E : Square N) (bs : List (PlannedBox N)) (bit : ZMod 2),
      Eᵀ = E ∧
      (∀ i, E i a = v i) ∧
      (∀ i j : Fin N, i.val < p ∨ p+k < i.val → E i j = 0) ∧
      bs.length = k ∧
      (∀ (j : ℕ) (hj : j < bs.length), (bs[j]).a.val = p+j ∧
        (bs[j]).b.val = p+j+1 ∧ (bs[j]).time = clock j) ∧
      wordMatrix (bs.flatMap PlannedBox.ops ++ [.diag when a bit]) * A = 1 ∧
      ∀ S : Square N,
        execute BoxOp.action (bs.flatMap PlannedBox.ops ++ [.diag when a bit])
          (A*S*Aᵀ+E) = S := by
  obtain ⟨F,bs,len,loc,back,inv,sym,out,control⟩ := path.phase_word v clock
  let x := v a - F a a
  let D := single a a x
  have sd : Dᵀ = D := by simp [D,transpose_single]
  have d0 (i j : Fin N) (h : i ≠ a) : D i j = 0 := by
    simp [D,h.symm]
  have da : D a a = x := by simp [D]
  refine ⟨F+D,bs,x,by rw [transpose_add,sym,sd],?_,?_,len,loc,?_,?_⟩
  · intro i
    rw [Matrix.add_apply]
    by_cases e : i = a
    · subst i
      rw [da]
      simp [x]
    rw [d0 i a e,add_zero]
    by_cases h : i.val < p ∨ p+k < i.val
    · rw [out i a h,zero i h]
    have h' : i.val < p+k := by omega
    rw [← transpose_apply F a i,sym]
    exact control a i ha (by omega) h'
  · intro i j h
    rw [Matrix.add_apply,out i j h,d0 i j (by omega),add_zero]
  · rw [wordMatrix_append]
    simpa [wordMatrix,linearMatrix] using inv
  · intro S
    rw [execute_append]
    change execute BoxOp.action (bs.flatMap PlannedBox.ops)
      (D + (A*S*Aᵀ+(F+D))) = S
    have h : D + (A*S*Aᵀ+(F+D)) = A*S*Aᵀ+F := by
      ext i j
      simp only [Matrix.add_apply]
      calc
        _ = (A*S*Aᵀ) i j + F i j + (D i j + D i j) := by ac_rfl
        _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]
    rw [h,back]
end LineReduction

/- OddInput -/
open Matrix
namespace LineReduction
variable {k n m : ℕ}

/-- A final unmatched pivot and a zero second term. Both boundary
vectors can start at the first active wire. -/
theorem odd_input (L : Square (k+n)) (P : Rect (k+n) (m+k)) (R : Square (m+k))
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P)
    (a : Fin (k+n)) (b : Fin (m+k)) (ha : a.val = k) (nz : P a b ≠ 0)
    (last : ∀ i j, P i j ≠ 0 → i.val ≤ k) :
    ∃ (u₁ u₂ : Fin (k+n) → ZMod 2) (v₁ v₂ : Fin (m+k) → ZMod 2),
      (∀ i : Fin (k+n), i.val < k → u₁ i = 0) ∧
      (∀ i : Fin (k+n), i.val = k → u₁ i = 1) ∧
      (∀ j : Fin (m+k), j.val < k → v₂ j.rev = 0) ∧
      (∀ j : Fin (m+k), j.val = k → v₂ j.rev = 1) ∧
      (∀ i : Fin k, P (Fin.castAdd n i) (Fin.natAdd m i.rev) ≠ 0) ∧
      L * P * R = inwardU L * inwardV R + vecMulVec u₁ v₁ + vecMulVec u₂ v₂ := by
  have br : b.rev.val = k := by
    have e := pivot_anti hp pack a b nz
    simp only [Fin.val_rev]
    omega
  have live : ∀ i : Fin k, P (Fin.castAdd n i) (Fin.natAdd m i.rev) ≠ 0 := by
    apply packed_inward_live hp pack
    intro i
    obtain ⟨j,hj,_⟩ := pack.1 a b nz (Fin.castAdd n i) (by
      change i.val < a.val
      omega)
    exact ⟨j,hj⟩
  have z : restCut L P R (a.val+1) = 0 := by
    have eq : tailP P (a.val+1) = 0 := by
      ext i j
      simp only [tailP,of_apply,Matrix.zero_apply]
      split
      · next h =>
        by_contra ne
        have e := last i j ne
        omega
      · rfl
    simp [restCut,eq]
  refine ⟨fun i => L i a,0,fun j => R b j,fun j => R b j,?_,?_,?_,?_,live,?_⟩
  · intro i hi
    exact hl.2 _ _ (by omega)
  · intro i hi
    have e : i = a := Fin.ext (hi.trans ha.symm)
    exact e.symm ▸ hl.1 a
  · intro j hj
    exact hr.2 _ _ (by
      apply Fin.rev_lt_rev.mp
      rw [Fin.rev_rev]
      omega)
  · intro j hj
    have e : j = b.rev := Fin.ext (hj.trans br.symm)
    change R b j.rev = 1
    rw [e,Fin.rev_rev,hr.1]
  · have e := peel_one L P R hp a b nz
    have z' : restCut L P R (k+1) = 0 := (congrArg (fun t => restCut L P R (t+1)) ha).symm.trans z
    rw [ha,z',add_zero] at e
    rw [front_tail L P R k,e,
      zero_vecMulVec,add_zero]
    change L * inwardFrontP k P * R + _ = _
    rw [(inward_factors L P R hl hr hp live).1]
end LineReduction

/- JoinWindow -/
open Matrix
namespace LineReduction
variable {k n m : ℕ}

def WindowConcentrated (k n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (S : Square ((k+n)+(m+k))) : Prop :=
    ∃ (A : Square (k+n)) (B : Square (m+k)) (U : Rect (k+n) k) (V : Rect k (m+k))
      (u : Fin (k+n) → ZMod 2) (v : Fin (m+k) → ZMod 2),
      WindowStair k (k+n) (n-1) A ∧ WindowStair k (m+k) (m-1) B ∧
      UnitLower (U.submatrix (Fin.castAdd n) id) ∧
      UnitLower (V.submatrix Fin.rev (Fin.natAdd m)) ∧
      let M := actOn (Fin.castAdd (m+k)) A * actOn (Fin.natAdd (k+n) ∘ Fin.rev) B
      let T := M*S*Mᵀ
      Tᵀ = T ∧
      cut (k+n) (m+k) T =
        U*V + vecMulVec u (Pi.single (⟨0,by omega⟩ : Fin (m+k)) 1) +
        vecMulVec (Pi.single (⟨k+n-1,by omega⟩ : Fin (k+n)) 1) v
theorem window_concentrate_given (hn : 0 < n) (hm : 0 < m)
    (S : Square ((k+n)+(m+k))) (sym : Sᵀ = S)
    (U₀ : Rect (k+n) k) (V₀ : Rect k (m+k))
    (ul : UnitLower (U₀.submatrix (Fin.castAdd n) id))
    (vr : UnitLower (V₀.submatrix Fin.rev (Fin.natAdd m)))
    (u₁ u₂ : Fin (k+n) → ZMod 2) (v₁ v₂ : Fin (m+k) → ZMod 2)
    (form : cut (k+n) (m+k) S = U₀*V₀ + vecMulVec u₁ v₁ + vecMulVec u₂ v₂)
    (A : Square (k+n)) (B : Square (m+k))
    (pa : WindowStair k (k+n) (n-1) A) (pb : WindowStair k (m+k) (m-1) B)
    (ca : A*ᵥu₁ = Pi.single (⟨k+n-1,by omega⟩ : Fin (k+n)) 1)
    (cb : B*ᵥ(v₂ ∘ Fin.rev) = Pi.single (⟨m+k-1,by omega⟩ : Fin (m+k)) 1) :
    WindowConcentrated k n m hn hm S := by
  let M := actOn (Fin.castAdd (m+k)) A * actOn (Fin.natAdd (k+n) ∘ Fin.rev) B
  have cm : cut (k+n) (m+k) (M*S*Mᵀ) = A * cut (k+n) (m+k) S * reverseTranspose B := by
    have tr : (mirrorMatrix B)ᵀ = reverseTranspose B := rfl
    have z := cut_actOn_pair A (mirrorMatrix B) S
    dsimp only at z
    rw [tr,← actOn_rev] at z
    exact z
  have right : v₂ ᵥ* reverseTranspose B = Pi.single (⟨0,by omega⟩ : Fin (m+k)) 1 := by
    funext j
    rw [reverseTranspose_vecMul,cb]
    have e : j.rev = (⟨m+k-1,by omega⟩ : Fin (m+k)) ↔ j = (⟨0,by omega⟩ : Fin (m+k)) := by
      rw [← Fin.rev_injective.eq_iff (a := j.rev) (b := (⟨m+k-1,by omega⟩ : Fin (m+k))),Fin.rev_rev]
      have h : (⟨m+k-1,by omega⟩ : Fin (m+k)).rev = (⟨0,by omega⟩ : Fin (m+k)) := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      rw [h]
    simp [Pi.single_apply,e]
  have fixedA (i : Fin k) (j : Fin (k+n)) :
      A (Fin.castAdd n i) j = (1 : Square (k+n)) (Fin.castAdd n i) j :=
    pa.prefix_rows _ _ i.isLt
  have fixedB (j : Fin k) (i : Fin (m+k)) :
      reverseTranspose B i (Fin.natAdd m j) = (1 : Square (m+k)) i (Fin.natAdd m j) := by
    have hj : (Fin.natAdd m j).rev.val < k := by
      simp only [Fin.val_rev,Fin.val_natAdd]
      omega
    rw [reverseTranspose_apply,pb.prefix_rows _ _ hj]
    simp [Matrix.one_apply, Fin.rev_injective.eq_iff,eq_comm]
  refine ⟨A,B,A*U₀,V₀*reverseTranspose B,A *ᵥ u₂,v₁ ᵥ* reverseTranspose B,?_,?_,?_,?_,?_,?_⟩
  · exact pa
  · exact pb
  · rw [retain_left _ _ fixedA]
    exact ul
  · rw [retain_right _ _ fixedB]
    exact vr
  · change (M*S*Mᵀ)ᵀ = M*S*Mᵀ
    simp [transpose_mul,sym,Matrix.mul_assoc]
  · change cut (k+n) (m+k) (M*S*Mᵀ) = _
    rw [cm,form]
    simp only [Matrix.mul_add,Matrix.add_mul,mul_vecMulVec,vecMulVec_mul,ca,right,Matrix.mul_assoc]
    ac_rfl

theorem window_concentrate (hn : 2 ≤ n) (hm : 2 ≤ m)
    (S : Square ((k+n)+(m+k))) (sym : Sᵀ = S)
    (L : Square (k+n)) (P : Rect (k+n) (m+k)) (R : Square (m+k))
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P)
    (i : Fin (k+n)) (j : Fin (m+k)) (hi : i.val = k+1) (nz : P i j ≠ 0)
    (last : ∀ i j, P i j ≠ 0 → i.val ≤ k+1)
    (form : cut (k+n) (m+k) S = L * P * R) :
    (∀ a : Fin k, P (Fin.castAdd n a) (Fin.natAdd m a.rev) ≠ 0) ∧
    WindowConcentrated k n m (by omega) (by omega) S := by
  obtain ⟨u₁,u₂,v₁,v₂,lu0,lu1,rv0,rv1,live,eq⟩ :=
    inward_input L P R hl hp hr pack i j hi nz last
  obtain ⟨A,pa,ca⟩ := window_carry_at k (by omega) u₁ (lu1 _ rfl) lu0
  obtain ⟨B,pb,cb⟩ := window_carry_second_at k (by omega) (v₂ ∘ Fin.rev)
    (rv0 _ (by change k<k+1; omega)) (rv1 _ rfl) (fun i h => rv0 i (by omega))
  refine ⟨live,window_concentrate_given (by omega) (by omega) S sym _ _
    (inward_left L hl) (inward_right R hr) u₁ u₂ v₁ v₂ (form.trans eq) A B ?_ ?_ ca cb⟩
  · simpa [show k+n-1-k = n-1 by omega] using pa
  · simpa [show m+k-1-k = m-1 by omega] using pb

theorem window_concentrate_odd (hn : 0 < n) (hm : 0 < m)
    (S : Square ((k+n)+(m+k))) (sym : Sᵀ = S)
    (L : Square (k+n)) (P : Rect (k+n) (m+k)) (R : Square (m+k))
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P)
    (i : Fin (k+n)) (j : Fin (m+k)) (hi : i.val = k) (nz : P i j ≠ 0)
    (last : ∀ i j, P i j ≠ 0 → i.val ≤ k)
    (form : cut (k+n) (m+k) S = L * P * R) :
    (∀ a : Fin k, P (Fin.castAdd n a) (Fin.natAdd m a.rev) ≠ 0) ∧
    WindowConcentrated k n m hn hm S := by
  obtain ⟨u₁,u₂,v₁,v₂,lu0,lu1,rv0,rv1,live,eq⟩ :=
    odd_input L P R hl hp hr pack i j hi nz last
  obtain ⟨A,pa,ca⟩ := window_carry_at k (by omega) u₁ (lu1 _ rfl) lu0
  obtain ⟨B,pb,cb⟩ := window_carry_at k (by omega) (v₂ ∘ Fin.rev) (rv1 _ rfl) rv0
  refine ⟨live,window_concentrate_given hn hm S sym _ _
    (inward_left L hl) (inward_right R hr) u₁ u₂ v₁ v₂ (form.trans eq) A B ?_ ?_ ca cb⟩
  · simpa [show k+n-1-k = n-1 by omega] using pa
  · simpa [show m+k-1-k = m-1 by omega] using pb
end LineReduction

/- ArmCorrection -/
open Matrix
namespace LineReduction
variable {n m : ℕ}

def anchor (a : Fin n) (u : Fin n → ZMod 2) : Square n :=
  of fun i j => if i = a then u j else if j = a then u i else 0

theorem anchor_symm (a : Fin n) (u : Fin n → ZMod 2) : (anchor a u)ᵀ = anchor a u := by
  ext i j
  by_cases e : i = a <;> by_cases h : j = a <;> simp [anchor,e,h]

theorem anchor_off (a : Fin n) (u : Fin n → ZMod 2) (i : Fin n) :
    anchor a u i a = u i := by
  by_cases h : i = a
  · subst i
    simp [anchor]
  · simp [anchor,h]

theorem cut_add (S T : Square (n+m)) : cut n m (S+T) = cut n m S + cut n m T := by
  simp [cut,Matrix.mul_add,Matrix.add_mul]

theorem boxCongr_add (a b : Fin n) (kind : StairBox) (S T : Square n) :
    boxCongr a b kind (S+T) = boxCongr a b kind S + boxCongr a b kind T := by
  simp [boxCongr,Matrix.mul_add,Matrix.add_mul]

/-- An intra-block correction contributes only the two prescribed
cross-cut arms after passing through the central SWAP−. -/
theorem anchor_transfer (a : Fin n) (b : Fin m)
    (u : Fin n → ZMod 2) (v : Fin m → ZMod 2) (vb : v b = 0) :
    let f : Fin n → Fin (n+m) := Fin.castAdd m
    let g : Fin m → Fin (n+m) := Fin.natAdd n
    let D := spread f (anchor a u) + spread g (anchor b v)
    cut n m (boxCongr (f a) (g b) .before D) =
      vecMulVec u (Pi.single b 1) + vecMulVec (Pi.single a 1) v := by
  dsimp only
  let f : Fin n → Fin (n+m) := Fin.castAdd m
  let g : Fin m → Fin (n+m) := Fin.natAdd n
  let D := spread f (anchor a u) + spread g (anchor b v)
  change cut n m (boxCongr (f a) (g b) .before D) = _
  have sep : ∀ i j, f i ≠ g j := side_separate
  have fi : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (Fin.val : Fin (n+m) → ℕ) h)
  have gi : Function.Injective g := by
    intro i j h
    have e := congrArg (Fin.val : Fin (n+m) → ℕ) h
    simp [g] at e
    exact Fin.ext e
  have ls := spread_symm f _ (anchor_symm a u)
  have sr := spread_symm g _ (anchor_symm b v)
  have ds : Dᵀ = D := by
    unfold D
    rw [transpose_add,ls,sr]
  have mix (i : Fin n) (j : Fin m) : D (f i) (g j) = 0 := by
    change (spread f (anchor a u) + spread g (anchor b v)) _ _ = _
    rw [Matrix.add_apply,spread_zero g _ _ _ (sep i),add_zero,
      ← transpose_apply (spread f (anchor a u)) (g j) (f i),ls]
    exact spread_zero f _ _ _ (fun r => (sep r j).symm)
  have aL (i : Fin n) : D (f i) (f a) = u i := by
    change (spread f (anchor a u) + spread g (anchor b v)) _ _ = _
    rw [Matrix.add_apply,spread_zero g _ _ _ (sep i),add_zero,
      spread_entry f fi,anchor_off]
  have aR (j : Fin m) : D (g b) (g j) = v j := by
    change (spread f (anchor a u) + spread g (anchor b v)) _ _ = _
    rw [Matrix.add_apply,spread_zero f _ _ _ (fun i => (sep i b).symm),zero_add,
      spread_entry g gi]
    simp [anchor]
  ext i j
  rw [cut_entry,Matrix.add_apply,vecMulVec_apply,vecMulVec_apply]
  change boxCongr (f a) (g b) .before D (f i) (g j) = _
  by_cases hi : i = a <;> by_cases hj : j = b
  · subst i j
    rw [swapMinus_center _ _ (sep _ _) _ ds,aL,mix]
    simp [vb]
  · subst i
    rw [boxCongr,box_fixed_col _ _ _ _ (sep _ _).symm (gi.ne hj),
      (swapMinus_rows (sep _ _) D _).1,mix,aR]
    simp [hj]
  · subst j
    have e := (swapMinus_rows (sep a b) (boxX (f a) (g b) .before * D)ᵀ (f i)).2
    rw [boxCongr,← transpose_apply (boxX (f a) (g b) .before * D * (boxX (f a) (g b) .before)ᵀ) (g b) (f i),
      transpose_mul,transpose_transpose,e]
    simp only [transpose_apply]
    rw [box_frozen _ _ _ _ (fi.ne hi) (sep _ _),aL]
    simp [hi]
  · rw [boxCongr_away _ _ _ _ _ _ (fi.ne hi) (sep _ _) (sep _ _).symm (gi.ne hj),mix]
    simp [hi,hj]

theorem center_compensate (S : Square (n+m)) (a : Fin n) (b : Fin m)
    (Q : Rect n m) (u : Fin n → ZMod 2) (v : Fin m → ZMod 2)
    (e : cut n m (boxCongr (Fin.castAdd m a) (Fin.natAdd n b) .before S) =
      Q + vecMulVec u (Pi.single b 1) + vecMulVec (Pi.single a 1) v) :
    let u' := fun i => if i = a then u i + v b else u i
    let v' := fun j => if j = b then 0 else v j
    let D := spread (Fin.castAdd m) (anchor a u') + spread (Fin.natAdd n) (anchor b v')
    cut n m (boxCongr (Fin.castAdd m a) (Fin.natAdd n b) .before (S + D)) = Q := by
  dsimp only
  let u' := fun i => if i = a then u i + v b else u i
  let v' := fun j => if j = b then 0 else v j
  have eq : vecMulVec u' (Pi.single b 1) + vecMulVec (Pi.single a 1) v' =
      vecMulVec u (Pi.single b 1) + vecMulVec (Pi.single a 1) v := by
    ext i j
    by_cases hi : i = a <;> by_cases hj : j = b <;>
      simp [vecMulVec_apply,u',v',hi,hj]
  rw [boxCongr_add,cut_add,e,anchor_transfer a b u' v' (by simp [v']),eq]
  ext i j
  simp only [Matrix.add_apply]
  let a₀ := vecMulVec u (Pi.single b 1) i j
  let b₀ := vecMulVec (Pi.single a 1) v i j
  calc
    _ = Q i j + ((a₀+b₀)+(a₀+b₀)) := by dsimp [a₀,b₀]; ac_rfl
    _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]
end LineReduction

/- BlockPhase -/
open Matrix
namespace LineReduction
variable {n m : ℕ}
theorem block_phase_transfer (a : Fin n) (b : Fin m)
    (L : Square n) (R : Square m) (sl : Lᵀ = L) (sr₀ : Rᵀ = R) (vb : R b b = 0) :
    let f : Fin n → Fin (n+m) := Fin.castAdd m
    let g : Fin m → Fin (n+m) := Fin.natAdd n
    let D := spread f L + spread g R
    cut n m (boxCongr (f a) (g b) .before D) =
      vecMulVec (fun i => L i a) (Pi.single b 1) + vecMulVec (Pi.single a 1) (R b) := by
  dsimp only
  let f : Fin n → Fin (n+m) := Fin.castAdd m
  let g : Fin m → Fin (n+m) := Fin.natAdd n
  let D := spread f L + spread g R
  change cut n m (boxCongr (f a) (g b) .before D) = _
  have sep : ∀ i j, f i ≠ g j := side_separate
  have fi : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (Fin.val : Fin (n+m) → ℕ) h)
  have gi : Function.Injective g := by
    intro i j h
    have e := congrArg (Fin.val : Fin (n+m) → ℕ) h
    simp [g] at e
    exact Fin.ext e
  have ls := spread_symm f _ sl
  have sr := spread_symm g _ sr₀
  have ds : Dᵀ = D := by
    unfold D
    rw [transpose_add,ls,sr]
  have mix (i : Fin n) (j : Fin m) : D (f i) (g j) = 0 := by
    change (spread f L + spread g R) _ _ = _
    rw [Matrix.add_apply,spread_zero g _ _ _ (sep i),add_zero,
      ← transpose_apply (spread f L) (g j) (f i),ls]
    exact spread_zero f _ _ _ (fun r => (sep r j).symm)
  have aL (i : Fin n) : D (f i) (f a) = L i a := by
    change (spread f L + spread g R) _ _ = _
    rw [Matrix.add_apply,spread_zero g _ _ _ (sep i),add_zero,
      spread_entry f fi]
  have aR (j : Fin m) : D (g b) (g j) = R b j := by
    change (spread f L + spread g R) _ _ = _
    rw [Matrix.add_apply,spread_zero f _ _ _ (fun i => (sep i b).symm),zero_add,
      spread_entry g gi]
  ext i j
  rw [cut_entry,Matrix.add_apply,vecMulVec_apply,vecMulVec_apply]
  change boxCongr (f a) (g b) .before D (f i) (g j) = _
  by_cases hi : i = a <;> by_cases hj : j = b
  · subst i j
    rw [swapMinus_center _ _ (sep _ _) _ ds,aL,mix]
    simp [vb]
  · subst i
    rw [boxCongr,box_fixed_col _ _ _ _ (sep _ _).symm (gi.ne hj),
      (swapMinus_rows (sep _ _) D _).1,mix,aR]
    simp [hj]
  · subst j
    have e := (swapMinus_rows (sep a b) (boxX (f a) (g b) .before * D)ᵀ (f i)).2
    rw [boxCongr,← transpose_apply (boxX (f a) (g b) .before * D * (boxX (f a) (g b) .before)ᵀ) (g b) (f i),
      transpose_mul,transpose_transpose,e]
    simp only [transpose_apply]
    rw [box_frozen _ _ _ _ (fi.ne hi) (sep _ _),aL]
    simp [hi]
  · rw [boxCongr_away _ _ _ _ _ _ (fi.ne hi) (sep _ _) (sep _ _).symm (gi.ne hj),mix]
    simp [hi,hj]


theorem center_compensate_rows (S : Square (n+m)) (a : Fin n) (b : Fin m)
    (Q : Rect n m) (u : Fin n → ZMod 2) (v : Fin m → ZMod 2)
    (e : cut n m (boxCongr (Fin.castAdd m a) (Fin.natAdd n b) .before S) =
      Q + vecMulVec u (Pi.single b 1) + vecMulVec (Pi.single a 1) v)
    (L : Square n) (R : Square m) (sl : Lᵀ = L) (sr : Rᵀ = R)
    (left : ∀ i, L i a = if i = a then u i + v b else u i)
    (right : ∀ j, R b j = if j = b then 0 else v j) :
    cut n m (boxCongr (Fin.castAdd m a) (Fin.natAdd n b) .before
      (S + (spread (Fin.castAdd m) L + spread (Fin.natAdd n) R))) = Q := by
  have eL : (fun i => L i a) = (fun i => if i = a then u i + v b else u i) := funext left
  have eR : R b = (fun j => if j = b then 0 else v j) := funext right
  have r0 : R b b = 0 := by simp [right]
  have compensate := center_compensate S a b Q u v e
  rw [boxCongr_add,cut_add,block_phase_transfer a b L R sl sr r0,eL,eR]
  dsimp only at compensate
  rw [boxCongr_add,cut_add,anchor_transfer a b _ _ (by simp)] at compensate
  exact compensate
end LineReduction

/- InwardExtend -/
open Matrix
namespace LineReduction
variable {k n m : ℕ}

def inwardExtendLeft (U : Rect (k+n) k) : Square (k+n) :=
  of fun i j => if hj : j.val < k then U i ⟨j.val,hj⟩ else (1 : Square (k+n)) i j

def inwardExtendRight (V : Rect k (m+k)) : Square (m+k) :=
  of fun i j => if hi : m ≤ i.val then V (Fin.rev ⟨i.val-m,by omega⟩) j else (1 : Square (m+k)) i j

theorem inwardU_extend (U : Rect (k+n) k) : inwardU (inwardExtendLeft U) = U := by
  ext i j
  simp [inwardU,inwardExtendLeft,Fin.isLt j]

theorem inwardV_extend (V : Rect k (m+k)) : inwardV (inwardExtendRight V) = V := by
  ext i j
  change (if hi : m ≤ m+i.rev.val then V (Fin.rev ⟨m+i.rev.val-m,by omega⟩) j else _) = _
  rw [dite_eq_left (by omega)]
  congr 1
  have eq : (⟨m+i.rev.val-m,by omega⟩ : Fin k) = i.rev := by
    apply Fin.ext
    simp
  rw [eq,Fin.rev_rev]

theorem inwardExtendLeft_lower (U : Rect (k+n) k)
    (tri : UnitLower (U.submatrix (Fin.castAdd n) id)) :
    UnitLower (inwardExtendLeft U) := by
  constructor
  · intro i
    by_cases hi : i.val < k
    · let t : Fin k := ⟨i.val,hi⟩
      have hi' : Fin.castAdd n t = i := Fin.ext rfl
      simpa [inwardExtendLeft,hi,hi',t] using tri.1 t
    · simp [inwardExtendLeft,hi]
  · intro i j lt
    by_cases hj : j.val < k
    · have hi : i.val < k := by omega
      let x : Fin k := ⟨i.val,hi⟩
      let y : Fin k := ⟨j.val,hj⟩
      have ix : Fin.castAdd n x = i := Fin.ext rfl
      have lt' : x < y := lt
      have e : U (Fin.castAdd n x) y = 0 := tri.2 x y lt'
      simpa [inwardExtendLeft,hj,ix,y] using e
    · simp [inwardExtendLeft,hj,Matrix.one_apply,ne_of_lt lt]

theorem inwardExtendRight_lower (V : Rect k (m+k))
    (tri : UnitLower (V.submatrix Fin.rev (Fin.natAdd m))) :
    UnitLower (inwardExtendRight V) := by
  constructor
  · intro i
    by_cases hi : m ≤ i.val
    · let t : Fin k := ⟨i.val-m,by omega⟩
      have it : Fin.natAdd m t = i := by apply Fin.ext; simp [t]; omega
      have e : V t.rev (Fin.natAdd m t) = 1 := tri.1 t
      simpa [inwardExtendRight,hi,it,t] using e
    · simp [inwardExtendRight,hi]
  · intro i j lt
    by_cases hi : m ≤ i.val
    · have hj : m ≤ j.val := by omega
      let x : Fin k := ⟨i.val-m,by omega⟩
      let y : Fin k := ⟨j.val-m,by omega⟩
      have jy : Fin.natAdd m y = j := by apply Fin.ext; simp [y]; omega
      have lt' : x < y := by change i.val-m < j.val-m; omega
      have e : V x.rev (Fin.natAdd m y) = 0 := tri.2 x y lt'
      simpa [inwardExtendRight,hi,jy,x] using e
    · simp [inwardExtendRight,hi,Matrix.one_apply,ne_of_lt lt]

/-- Elimination on the outside triangular blocks returns a full triangular
factorization for the retained packed pivots. -/
theorem cancel_inward_front_arms
    (L : Square (k+n)) (P : Rect (k+n) (m+k)) (R : Square (m+k))
    (w : Fin (k+n) → ZMod 2) (v : Fin (m+k) → ZMod 2)
    (x : Fin (k+n)) (y : Fin (m+k)) (hx : k ≤ x.val) (hy : y.val < m)
    (hL : UnitLower L) (hR : UnitLower R) (hp : PartialPerm P)
    (live : ∀ i : Fin k, P (Fin.castAdd n i) (Fin.natAdd m i.rev) ≠ 0) :
    ∃ (L' : Square (k+n)) (R' : Square (m+k))
      (w' : Fin (k+n) → ZMod 2) (v' : Fin (m+k) → ZMod 2),
      UnitLower L' ∧ UnitLower R' ∧
      (∀ i : Fin k, w' (Fin.castAdd n i) = 0) ∧
      (∀ j : Fin k, v' (Fin.natAdd m j) = 0) ∧
      L*inwardFrontP k P*R + vecMulVec w (Pi.single y 1) + vecMulVec (Pi.single x 1) v =
        L'*inwardFrontP k P*R' + vecMulVec w' (Pi.single y 1) + vecMulVec (Pi.single x 1) v' := by
  obtain ⟨e,ul,vr⟩ := inward_factors L P R hL hR hp live
  obtain ⟨U',V',w',v',eu,ev,w0,v0,rewrite⟩ :=
    cancel_inward_arms (inwardU L) (inwardV R) w v x y hx hy ul vr
  have ul' : UnitLower (U'.submatrix (Fin.castAdd n) id) := by rwa [eu]
  have vr' : UnitLower (V'.submatrix Fin.rev (Fin.natAdd m)) := by
    have he := congrArg (fun M : Square k => M.submatrix Fin.rev id) ev
    exact he.symm ▸ vr
  have hL' := inwardExtendLeft_lower U' ul'
  have hR' := inwardExtendRight_lower V' vr'
  refine ⟨_,_,w',v',hL',hR',w0,v0,?_⟩
  rw [e,(inward_factors _ _ _ hL' hR' hp live).1,
    inwardU_extend,inwardV_extend,rewrite]

end LineReduction

/- InwardRoundWord -/
open Matrix
namespace LineReduction
variable {k n m : ℕ}

def InwardRoundResult {k n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (S : Square ((k+n)+(m+k))) (P : Rect (k+n) (m+k))
    (clockL clockR : ℕ → ℕ) (diagL diagR mid : ℕ) : Prop :=
    ∃ (D : Square ((k+n)+(m+k))) (L' : Square (k+n)) (R' : Square (m+k))
      (ls : List (PlannedBox (k+n))) (rs : List (PlannedBox (m+k))) (bitL bitR : ZMod 2),
      Dᵀ = D ∧ UnitLower L' ∧ UnitLower R' ∧ cut (k+n) (m+k) D = L'*inwardFrontP k P*R' ∧
      ls.length = n-1 ∧ rs.length = m-1 ∧
      (∀ s : ℕ, ∀ h : s < ls.length, ls[s].a.val = k+s ∧ ls[s].b.val = k+s+1 ∧ ls[s].time = clockL s) ∧
      (∀ s : ℕ, ∀ h : s < rs.length, rs[s].a.val = k+s ∧ rs[s].b.val = k+s+1 ∧ rs[s].time = clockR s) ∧
      let a : Fin (k+n) := ⟨k+n-1,by omega⟩
      let b : Fin (m+k) := ⟨0,by omega⟩
      let f : Fin (k+n) → Fin ((k+n)+(m+k)) := Fin.castAdd (m+k)
      let g : Fin (m+k) → Fin ((k+n)+(m+k)) := Fin.natAdd (k+n)
      let p := (ls.flatMap PlannedBox.ops ++ [BoxOp.diag diagL a bitL]).map (BoxOp.lift f)
      let q := (rs.flatMap PlannedBox.ops ++ [BoxOp.diag diagR b.rev bitR]).map (BoxOp.lift (g ∘ Fin.rev))
      execute BoxOp.action (p ++ q ++ inverseBox mid (f a) (g b) 0 .before) D = S

theorem inward_round_core (hn : 0 < n) (hm : 0 < m)
    (S : Square ((k+n)+(m+k))) (P : Rect (k+n) (m+k)) (hp : PartialPerm P)
    (live : ∀ a : Fin k, P (Fin.castAdd n a) (Fin.natAdd m a.rev) ≠ 0)
    (concentration : WindowConcentrated k n m hn hm S)
    (clockL clockR : ℕ → ℕ) (diagL diagR mid : ℕ) :
    InwardRoundResult hn hm S P clockL clockR diagL diagR mid := by
  let a : Fin (k+n) := ⟨k+n-1,by omega⟩
  let b : Fin (m+k) := ⟨0,by omega⟩
  let f : Fin (k+n) → Fin ((k+n)+(m+k)) := Fin.castAdd (m+k)
  let g : Fin (m+k) → Fin ((k+n)+(m+k)) := Fin.natAdd (k+n)
  have av : a.val = k+(n-1) := by change k+n-1 = k+(n-1); omega
  have bv : b.val = 0 := rfl
  have br : b.rev.val = k+(m-1) := by simp only [Fin.val_rev,bv]; omega
  have fi : Function.Injective f := by
    intro x y h
    exact Fin.ext (congrArg (Fin.val : Fin ((k+n)+(m+k)) → ℕ) h)
  have gi : Function.Injective g := by
    intro x y h
    have e := congrArg (Fin.val : Fin ((k+n)+(m+k)) → ℕ) h
    simp [g] at e
    omega
  have sep : ∀ x y, f x ≠ g y := side_separate
  obtain ⟨A,B,U,V,w,v,pa,pb,ul,vr,st,cut_eq⟩ := concentration
  let M := actOn f A * actOn (g ∘ Fin.rev) B
  let T := M*S*Mᵀ
  change Tᵀ = T at st
  change cut (k+n) (m+k) T = U*V + vecMulVec w (Pi.single b 1) + vecMulVec (Pi.single a 1) v at cut_eq
  obtain ⟨U',V',u',v',keepL,keepR,zl,zr,transfer⟩ :=
    transfer_absorb T st a b (by omega) (by omega) U V w v ul vr cut_eq
  let u := fun x => if x = a then u' x + v' b else u' x
  let v := fun y => if y = b.rev then 0 else v' y.rev
  have uz (x : Fin (k+n)) (hx : x.val < k ∨ k+(n-1) < x.val) : u x = 0 := by
    have lt : x.val < k := by omega
    have xx : x = Fin.castAdd n (⟨x.val,lt⟩ : Fin k) := Fin.ext rfl
    have ne : x ≠ a := by omega
    simp [u,ne,show u' x = 0 from xx.symm ▸ zl ⟨x.val,lt⟩]
  have vz (y : Fin (m+k)) (hy : y.val < k ∨ k+(m-1) < y.val) : v y = 0 := by
    have lt : y.val < k := by omega
    have lower : m ≤ y.rev.val := by simp only [Fin.val_rev]; omega
    let z : Fin k := ⟨y.rev.val-m,by omega⟩
    have yz : y.rev = Fin.natAdd m z := by apply Fin.ext; simp [z]; omega
    have ne : y ≠ b.rev := by omega
    simp [v,ne,yz,zr]
  obtain ⟨E,ls,le,se,el,_,llen,ll,pinv,pback⟩ := pa.phase_column a av u uz clockL diagL
  obtain ⟨F,rs,re,sf,fr,_,rlen,rr,qinv,qback⟩ := pb.phase_column b.rev br v vz clockR diagR
  let p := ls.flatMap PlannedBox.ops ++ [BoxOp.diag diagL a le]
  let q := rs.flatMap PlannedBox.ops ++ [BoxOp.diag diagR b.rev re]
  have pe : execute BoxOp.action p E = 0 := by simpa [p] using pback 0
  have qe : execute BoxOp.action q F = 0 := by simpa [q] using qback 0
  have right (y : Fin (m+k)) : mirrorMatrix F b y = if y = b then 0 else v' y := by
    rw [mirrorMatrix_apply,← transpose_apply F y.rev b.rev,sf,fr]
    simp [v,Fin.rev_injective.eq_iff]
  have sr : (mirrorMatrix F)ᵀ = mirrorMatrix F := by rw [mirrorMatrix,transpose_submatrix,sf]
  let T' := T + (spread f E + spread g (mirrorMatrix F))
  let D := boxCongr (f a) (g b) .before T'
  have td : T'ᵀ = T' := by simp [T',st,spread_symm f E se,spread_symm g _ sr]
  have sd : Dᵀ = D := by simp [D,boxCongr,transpose_mul,td,Matrix.mul_assoc]
  have cr : cut (k+n) (m+k) D = U'*V' :=
    center_compensate_rows T a b _ u' v' transfer E (mirrorMatrix F) se sr el right
  have goodU : UnitLower (U'.submatrix (Fin.castAdd n) id) := by rwa [keepL]
  have keepV' := congrArg (fun M : Square k => M.submatrix Fin.rev id) keepR
  have goodV : UnitLower (V'.submatrix Fin.rev (Fin.natAdd m)) := keepV'.symm ▸ vr
  have hl' := inwardExtendLeft_lower U' goodU
  have hr' := inwardExtendRight_lower V' goodV
  refine ⟨D,inwardExtendLeft U',inwardExtendRight V',ls,rs,le,re,
    sd,hl',hr',?_,llen,rlen,ll,rr,?_⟩
  · rw [(inward_factors _ _ _ hl' hr' hp live).1,inwardU_extend,inwardV_extend,cr]
  · change execute BoxOp.action
      (p.map (BoxOp.lift f) ++ q.map (BoxOp.lift (g ∘ Fin.rev)) ++
        inverseBox mid (f a) (g b) 0 .before) D = S
    have adj : lineAdjacent (f a) (g b) := Or.inl (by simp [f,g,a,b]; omega)
    have inv := inverse_box_action mid (f a) (g b) adj 0 .before T'
    have restore : execute BoxOp.action (inverseBox mid (f a) (g b) 0 .before) D = T' := by
      simpa [D,boxCongr,correction,boxCorrection,Matrix.single_zero] using inv
    rw [execute_append,restore]
    exact pair_inverse f g fi gi sep A B p q E F pe qe pinv qinv S

theorem inward_round_word (hn : 2 ≤ n) (hm : 2 ≤ m)
    (S : Square ((k+n)+(m+k))) (sym : Sᵀ = S)
    (L : Square (k+n)) (P : Rect (k+n) (m+k)) (R : Square (m+k))
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P)
    (i : Fin (k+n)) (j : Fin (m+k)) (hi : i.val = k+1) (nz : P i j ≠ 0)
    (last : ∀ i j, P i j ≠ 0 → i.val ≤ k+1)
    (form : cut (k+n) (m+k) S = L*P*R)
    (clockL clockR : ℕ → ℕ) (diagL diagR mid : ℕ) :
    InwardRoundResult (by omega) (by omega) S P clockL clockR diagL diagR mid := by
  obtain ⟨live, conc⟩ := window_concentrate hn hm S sym L P R hl hp hr pack i j hi nz last form
  exact inward_round_core _ _ S P hp live conc clockL clockR diagL diagR mid

theorem inward_round_odd (hn : 0 < n) (hm : 0 < m)
    (S : Square ((k+n)+(m+k))) (sym : Sᵀ = S)
    (L : Square (k+n)) (P : Rect (k+n) (m+k)) (R : Square (m+k))
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P)
    (i : Fin (k+n)) (j : Fin (m+k)) (hi : i.val = k) (nz : P i j ≠ 0)
    (last : ∀ i j, P i j ≠ 0 → i.val ≤ k)
    (form : cut (k+n) (m+k) S = L*P*R)
    (clockL clockR : ℕ → ℕ) (diagL diagR mid : ℕ) :
    InwardRoundResult hn hm S P clockL clockR diagL diagR mid := by
  obtain ⟨live, conc⟩ := window_concentrate_odd hn hm S sym L P R hl hp hr pack i j hi nz last form
  exact inward_round_core _ _ S P hp live conc clockL clockR diagL diagR mid
end LineReduction

/- CutRecursion -/
open Matrix
namespace LineReduction
variable {N M : ℕ}

structure CutRound (N M : ℕ) where
  kept : ℕ
  left : List (PlannedBox N)
  right : List (PlannedBox M)
  leftBit : ZMod 2
  rightBit : ZMod 2

def CutRound.ops (hn : 0 < N) (hm : 0 < M) (r : CutRound N M)
    (diagL diagR mid : ℕ) : List (BoxOp (N+M)) :=
  let a : Fin N := ⟨N-1,by omega⟩
  let b : Fin M := ⟨0,hm⟩
  let f : Fin N → Fin (N+M) := Fin.castAdd M
  let g : Fin M → Fin (N+M) := Fin.natAdd N
  ((r.left.flatMap PlannedBox.ops ++ [BoxOp.diag diagL a r.leftBit]).map (BoxOp.lift f)) ++
  ((r.right.flatMap PlannedBox.ops ++ [BoxOp.diag diagR b.rev r.rightBit]).map (BoxOp.lift (g ∘ Fin.rev))) ++
  inverseBox mid (f a) (g b) 0 .before

def CutRound.Shape (r : CutRound N M) (clockL clockR : ℕ → ℕ) : Prop :=
  r.kept < N ∧ r.kept < M ∧
  r.left.length = N-1-r.kept ∧ r.right.length = M-1-r.kept ∧
  (∀ s : ℕ, ∀ h : s < r.left.length,
    r.left[s].a.val = r.kept+s ∧ r.left[s].b.val = r.kept+s+1 ∧ r.left[s].time = clockL s) ∧
  (∀ s : ℕ, ∀ h : s < r.right.length,
    r.right[s].a.val = r.kept+s ∧ r.right[s].b.val = r.kept+s+1 ∧ r.right[s].time = clockR s)

def RankProfile (P : Rect N M) (r : ℕ) : Prop :=
  r ≤ N ∧ r ≤ M ∧
  (∀ i j, P i j ≠ 0 → i.val < r) ∧
  (∀ i : Fin N, i.val < r → ∃ j, P i j ≠ 0)

theorem RankProfile.front {P : Rect N M} {r k : ℕ} (rank : RankProfile P r) (h : k ≤ r) :
    RankProfile (inwardFrontP k P) k := by
  refine ⟨h.trans rank.1,h.trans rank.2.1,?_,?_⟩
  · intro i j nz
    by_contra e
    exact nz (by simp [inwardFrontP,e])
  · intro i hi
    obtain ⟨j,hj⟩ := rank.2.2.2 i (hi.trans_le h)
    exact ⟨j,by simpa [inwardFrontP,hi] using hj⟩

theorem rank_profile {P : Rect N M} (hp : PartialPerm P) (pk : Packed P) :
    ∃ r, RankProfile P r := by
  classical
  by_cases h : ∃ i j, P i j ≠ 0
  · obtain ⟨i,j,ij⟩ := h
    let fs := Finset.univ.filter fun i : Fin N => ∃ j, P i j ≠ 0
    have ne : fs.Nonempty := ⟨i,by simp [fs,show ∃ j, P i j ≠ 0 from ⟨j,ij⟩]⟩
    let a := fs.max' ne
    obtain ⟨b,hb⟩ : ∃ b, P a b ≠ 0 := by
      simpa [fs] using fs.max'_mem ne
    have anti := pivot_anti hp pk a b hb
    refine ⟨a.val+1,by omega,by omega,?_,?_⟩
    · intro x y xy
      have mem : x ∈ fs := by simp [fs,show ∃ j, P x j ≠ 0 from ⟨y,xy⟩]
      have e : x ≤ a := fs.le_max' x mem
      omega
    · intro x hx
      by_cases e : x = a
      · subst x
        exact ⟨b,hb⟩
      obtain ⟨y,hy,_⟩ := pk.1 a b hb x (by omega)
      exact ⟨y,hy⟩
  · exact ⟨0,Nat.zero_le _,Nat.zero_le _,fun i j nz => (h ⟨i,j,nz⟩).elim, by simp⟩

/-- At odd rank the first elimination removes one pivot. All later
nonterminal ranks are even and remove two pivots. -/
def retained (r : ℕ) : ℕ := if r % 2 = 1 then r-1 else r-2

theorem retained_lt (r : ℕ) (pos : 0 < r) : retained r < r := by
  unfold retained
  split <;> omega

theorem retained_even (r : ℕ) : retained r % 2 = 0 := by
  unfold retained
  split <;> omega

theorem cut_round_at (hn : 0 < N) (hm : 0 < M) (r : ℕ) (pos : 0 < r)
    (S : Square (N+M)) (sym : Sᵀ = S) (L : Square N) (P : Rect N M) (R : Square M)
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P)
    (rank : RankProfile P r) (form : cut N M S = L*P*R)
    (clockL clockR : ℕ → ℕ) (diagL diagR mid : ℕ) :
    ∃ (D : Square (N+M)) (L' : Square N) (R' : Square M) (w : CutRound N M),
      Dᵀ = D ∧ UnitLower L' ∧ UnitLower R' ∧
      cut N M D = L'*inwardFrontP (retained r) P*R' ∧
      w.kept = retained r ∧ w.Shape clockL clockR ∧
      execute BoxOp.action (w.ops hn hm diagL diagR mid) D = S := by
  have lt := retained_lt r pos
  let k := retained r
  have kN : k < N := lt.trans_le rank.1
  have kM : k < M := lt.trans_le rank.2.1
  let n := N-k
  let m := M-k
  have en : N = k+n := by unfold n; omega
  have em : M = m+k := by unfold m; omega
  clear_value n m
  subst N M
  let i : Fin (k+n) := ⟨r-1,by have := rank.1; omega⟩
  have iv : i.val = r-1 := rfl
  obtain ⟨j,nz⟩ := rank.2.2.2 i (by omega)
  have fn : 0 < n := by omega
  have fm : 0 < m := by omega
  have hlast (a b) (ab : P a b ≠ 0) : a.val ≤ r-1 := by
    have e := rank.2.2.1 a b ab
    omega
  have result : InwardRoundResult fn fm S P clockL clockR diagL diagR mid := by
    by_cases oe : r % 2 = 1
    · have ke : k = r-1 := by simp [k,retained,oe]
      exact inward_round_odd fn fm S sym L P R hl hp hr pack i j (by omega) nz
        (fun a b h => (hlast a b h).trans (by omega)) form clockL clockR diagL diagR mid
    · have ke : k = r-2 := by simp [k,retained,oe]
      exact inward_round_word (by have := rank.1; omega) (by have := rank.2.1; omega)
        S sym L P R hl hp hr pack i j (by omega) nz
        (fun a b h => (hlast a b h).trans (by omega)) form clockL clockR diagL diagR mid
  obtain ⟨D,L',R',ls,rs,bitL,bitR,sd,hL,hR,eq,ll,rr,lrs,rrs,back⟩ := result
  have hlenL : ls.length = k+n-1-k := ll.trans (by omega)
  have hlenR : rs.length = m+k-1-k := rr.trans (by omega)
  exact ⟨D,L',R',⟨k,ls,rs,bitL,bitR⟩,sd,hL,hR,eq,rfl,
    ⟨kN,kM,hlenL,hlenR,lrs,rrs⟩,back⟩
end LineReduction

/- CutTrace -/
open Matrix
namespace LineReduction
variable {N M : ℕ}

theorem cut_trace (hn : 0 < N) (hm : 0 < M) (r : ℕ)
    (S : Square (N+M)) (sym : Sᵀ = S) (L : Square N) (P : Rect N M) (R : Square M)
    (hl : UnitLower L) (hp : PartialPerm P) (hr : UnitLower R) (pack : Packed P)
    (rank : RankProfile P r) (form : cut N M S = L*P*R)
    (clockL clockR : ℕ → ℕ → ℕ) (diagL diagR mid : ℕ → ℕ) :
    ∃ (D : Square (N+M)) (ws : List (CutRound N M)),
      Dᵀ = D ∧ cut N M D = 0 ∧
      ws.Pairwise (fun a b => b.kept < a.kept) ∧
      (∀ w ∈ ws, w.kept < r ∧ w.kept % 2 = 0 ∧ w.Shape (clockL w.kept) (clockR w.kept)) ∧
      execute BoxOp.action (ws.flatMap (fun w => w.ops hn hm (diagL w.kept) (diagR w.kept) (mid w.kept))) D = S := by
  by_cases e : r = 0
  · subst r
    have p0 : P = 0 := by
      ext i j
      by_contra ne
      have h := rank.2.2.1 i j (by simpa using ne)
      omega
    exact ⟨S,[],sym,by simp [form,p0],by simp,by simp,rfl⟩
  let k := retained r
  have pos : 0 < r := Nat.pos_of_ne_zero e
  have lt : k < r := retained_lt r pos
  obtain ⟨D,L',R',w,sd,hl',hr',fD,ke,shape,step⟩ :=
    cut_round_at hn hm r pos S sym L P R hl hp hr pack rank form
      (clockL k) (clockR k) (diagL k) (diagR k) (mid k)
  change w.kept = k at ke
  obtain ⟨T,ws,st,zero,pair,props,done⟩ :=
    cut_trace hn hm k D sd L' (inwardFrontP k P) R'
      hl' (front_partial hp k) hr' (front_packed hp pack k) (rank.front lt.le) fD
      clockL clockR diagL diagR mid
  refine ⟨T,w::ws,st,zero,List.pairwise_cons.mpr ⟨?_,pair⟩,?_,?_⟩
  · intro a ha
    exact (props a ha).1.trans_eq ke.symm
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact ⟨ke ▸ lt,ke ▸ retained_even r,by rwa [ke]⟩
    · obtain ⟨ab,ev,sh⟩ := props a mem
      exact ⟨ab.trans lt,ev,sh⟩
  · rw [List.flatMap_cons,execute_append,done,ke]
    exact step
termination_by r
decreasing_by exact lt
end LineReduction

/- JointTrace -/
open Matrix
namespace LineReduction.GlobalTiming
variable {l r : ℕ}

theorem assemble_joining (hl : 0 < l) (hr : 0 < r)
    (clockL clockR : ℕ → ℕ → ℕ) (diagL diagR mid : ℕ → ℕ)
    (step : ∀ w : CutRound l r, w.kept % 2 = 0 → w.Shape (clockL w.kept) (clockR w.kept) →
      ∃ cs : List (Chunk l r),
        cs.Pairwise (fun a b => b.label.Before a.label) ∧
        (∀ a ∈ cs, ∃ e, a.label = Box.joining w.kept e) ∧
        ∀ S : Square (l+r), execute BoxOp.action (cs.flatMap Chunk.ops) S =
          execute BoxOp.action (w.ops hl hr (diagL w.kept) (diagR w.kept) (mid w.kept)) S)
    (ws : List (CutRound l r)) (order : ws.Pairwise (fun a b => b.kept < a.kept))
    (ok : ∀ w ∈ ws, w.kept % 2 = 0 ∧ w.Shape (clockL w.kept) (clockR w.kept)) :
    ∃ cs : List (Chunk l r),
      cs.Pairwise (fun a b => b.label.Before a.label) ∧
      (∀ a ∈ cs, ∃ w ∈ ws, ∃ e, a.label = Box.joining w.kept e) ∧
      ∀ S : Square (l+r), execute BoxOp.action (cs.flatMap Chunk.ops) S =
        execute BoxOp.action (ws.flatMap
          (fun w => w.ops hl hr (diagL w.kept) (diagR w.kept) (mid w.kept))) S := by
  induction ws with
  | nil => exact ⟨[],by simp,by simp,fun _ => rfl⟩
  | cons w ws ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp order
    obtain ⟨ce,sh⟩ := ok w List.mem_cons_self
    obtain ⟨front,fo,fl,fe⟩ := step w ce sh
    obtain ⟨tail,tailOrder,tl,te⟩ := ih hs (fun w hw => ok w (by simp [hw]))
    refine ⟨front++tail,List.pairwise_append.mpr ⟨fo,tailOrder,?_⟩,?_,?_⟩
    · intro a ha b hb
      obtain ⟨e,ea⟩ := fl a ha
      obtain ⟨v,hv,z,eb⟩ := tl b hb
      rw [ea,eb]
      exact Or.inl (h v hv)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨e,he⟩ := fl a ha
        exact ⟨w,List.mem_cons_self,e,he⟩
      · obtain ⟨v,hv,e,he⟩ := tl a ha
        exact ⟨v,List.mem_cons_of_mem _ hv,e,he⟩
    · intro S
      rw [List.flatMap_append,List.flatMap_cons,execute_append,execute_append,fe,te]

theorem ready_with_joining (hl : 0 < l) (hr : 0 < r)
    (S : Square (l+r)) (sym : Sᵀ = S)
    (L : Square l) (P : Rect l r) (R : Square r)
    (hL : UnitLower L) (hp : PartialPerm P) (hR : UnitLower R) (pack : Packed P)
    (form : cut l r S = L*P*R)
    (clockL clockR : ℕ → ℕ → ℕ) (diagL diagR mid : ℕ → ℕ)
    (step : ∀ w : CutRound l r, w.kept % 2 = 0 → w.Shape (clockL w.kept) (clockR w.kept) →
      ∃ cs : List (Chunk l r),
        cs.Pairwise (fun a b => b.label.Before a.label) ∧
        (∀ a ∈ cs, ∃ e, a.label = Box.joining w.kept e) ∧
        ∀ S : Square (l+r), execute BoxOp.action (cs.flatMap Chunk.ops) S =
          execute BoxOp.action (w.ops hl hr (diagL w.kept) (diagR w.kept) (mid w.kept)) S) :
    Ready S (2*(max l r+1)) := by
  obtain ⟨rank,prof⟩ := rank_profile hp pack
  obtain ⟨D,ws,sd,dc,order,props,back⟩ :=
    cut_trace hl hr rank S sym L P R hL hp hR pack prof form clockL clockR diagL diagR mid
  obtain ⟨js,jo,jl,je⟩ := assemble_joining hl hr clockL clockR diagL diagR mid step ws order
    (fun w hw => (props w hw).2)
  obtain ⟨Z,ins,zr,io,il,ie⟩ := split_chunks hl D sd dc
  have seq : (js++ins).Pairwise (fun a b => b.label.Before a.label) := by
    refine List.pairwise_append.mpr ⟨jo,io,?_⟩
    intro a ha b hb
    obtain ⟨w,_,x,e⟩ := jl a ha
    obtain ⟨s,q,d,f⟩ := il b hb
    rw [e,f]
    trivial
  have e : execute BoxOp.action ((js++ins).flatMap Chunk.ops) Z = S := by
    rw [List.flatMap_append,execute_append,ie,je,back]
  have ready := compile_chunks (js++ins) seq zr
  rw [e] at ready
  simpa using ready
end LineReduction.GlobalTiming

/- CentralBundle -/
open Matrix
namespace LineReduction
variable {N M : ℕ}

theorem execute_move_diag {n : ℕ} {ops : List (BoxOp n)} (time : ℕ) (i : Fin n) (v : ZMod 2)
    (apart : ∀ a ∈ ops, lineDisjoint (i,i) a.support) (S : Square n) :
    (BoxOp.diag time i v).action (execute BoxOp.action ops S) =
      execute BoxOp.action ops ((BoxOp.diag time i v).action S) := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    change (BoxOp.diag time i v).action (a.action (execute BoxOp.action ops S)) =
      a.action (execute BoxOp.action ops ((BoxOp.diag time i v).action S))
    rw [op_disjoint_comm _ _ (apart a (by simp))]
    exact congrArg a.action (ih (fun b hb => apart b (by simp [hb])))

def centerBox4 {n : ℕ} (t : ℕ) (a b : Fin n) (x y : ZMod 2) : List (BoxOp n) :=
  [BoxOp.diag (4*t) a x, BoxOp.diag (4*t) b y] ++ inverseBox4 t a b 0 .before

def CutRound.ops4 (hn : 0 < N) (hm : 0 < M) (r : CutRound N M) (t : ℕ) :
    List (BoxOp (N+M)) :=
  let a : Fin N := ⟨N-1,by omega⟩
  let b : Fin M := ⟨0,hm⟩
  let f : Fin N → Fin (N+M) := Fin.castAdd M
  let g : Fin M → Fin (N+M) := Fin.natAdd N
  ((r.left.flatMap PlannedBox.ops4).map (BoxOp.lift f)) ++
    ((r.right.flatMap PlannedBox.ops4).map (BoxOp.lift (g ∘ Fin.rev))) ++
    centerBox4 t (f a) (g b) r.leftBit r.rightBit

/-- The two local phases can be carried by the central box slot.
Moving the left phase through the right-hand word does not change its action. -/
theorem CutRound.execute_ops4 (hn : 0 < N) (hm : 0 < M) (r : CutRound N M)
    (diagL diagR mid t : ℕ) (S : Square (N+M)) :
    execute BoxOp.action (r.ops4 hn hm t) S =
      execute BoxOp.action (r.ops hn hm diagL diagR mid) S := by
  let a : Fin N := ⟨N-1,by omega⟩
  let b : Fin M := ⟨0,hm⟩
  let f : Fin N → Fin (N+M) := Fin.castAdd M
  let g : Fin M → Fin (N+M) := Fin.natAdd N
  let left := (r.left.flatMap PlannedBox.ops).map (BoxOp.lift f)
  let right := (r.right.flatMap PlannedBox.ops).map (BoxOp.lift (g ∘ Fin.rev))
  let center := inverseBox mid (f a) (g b) 0 .before
  let lPhase := BoxOp.diag diagL (f a) r.leftBit
  let rPhase := BoxOp.diag diagR (g b) r.rightBit
  have aside : ∀ op ∈ right, lineDisjoint (f a,f a) op.support := by
    intro op h
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    rw [BoxOp.lift_support]
    have sep (i : Fin M) : f a ≠ g i := by
      intro e
      have z := congrArg Fin.val e
      simp [f,g] at z
      omega
    exact ⟨sep _,sep _,sep _,sep _⟩
  have centerAction :
      execute BoxOp.action (centerBox4 t (f a) (g b) r.leftBit r.rightBit) S =
      lPhase.action (rPhase.action (execute BoxOp.action center S)) := by
    rw [centerBox4,execute_append,inverseBox4_action mid]
    rfl
  have old :
      r.ops hn hm diagL diagR mid =
      (left ++ [lPhase]) ++ (right ++ [rPhase]) ++ center := by
    simp only [CutRound.ops,List.map_append,List.map_cons,List.map_nil]
    dsimp only [left,right,center,lPhase,rPhase,BoxOp.lift]
    simp only [Function.comp_apply,Fin.rev_rev]
    rfl
  rw [old,CutRound.ops4,execute_append,execute_append,centerAction,
    execute_lifted_flatMap_ops4,execute_lifted_flatMap_ops4]
  simp only [execute_append]
  change execute BoxOp.action left
      (execute BoxOp.action right (lPhase.action (rPhase.action (execute BoxOp.action center S)))) =
    execute BoxOp.action left
      (lPhase.action (execute BoxOp.action right (rPhase.action (execute BoxOp.action center S))))
  rw [execute_move_diag diagL (f a) r.leftBit aside]
theorem execute_cut_rounds_ops4 (hn : 0 < N) (hm : 0 < M) (ws : List (CutRound N M))
    (diagL diagR mid clock : ℕ → ℕ) (S : Square (N+M)) :
    execute BoxOp.action (ws.flatMap (fun w => w.ops4 hn hm (clock w.kept))) S =
      execute BoxOp.action
        (ws.flatMap (fun w => w.ops hn hm (diagL w.kept) (diagR w.kept) (mid w.kept))) S := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons,List.flatMap_cons,execute_append,execute_append,ih,
      w.execute_ops4 hn hm]

end LineReduction

/- JoiningChunks -/
namespace LineReduction.GlobalTiming
open Matrix
variable {l r : ℕ}

/-- Clock of the box whose outer endpoint has local index `k+j`. -/
def joiningClock (l r : ℕ) (s : Side) (k j : ℕ) : ℕ :=
  (Box.joining k (.side s (width l r s - 1 - (k+j)))).clock l r

def LocalBox.ofPlanned {n : ℕ} (p : PlannedBox n) : LocalBox n :=
  ⟨p.a,p.b,some (p.kind,p.bit),p.time⟩

theorem flatMap_ofPlanned {n : ℕ} (ps : List (PlannedBox n)) :
    (ps.map LocalBox.ofPlanned).flatMap LocalBox.ops = ps.flatMap PlannedBox.ops := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp [LocalBox.ofPlanned,LocalBox.ops,PlannedBox.ops,ih]

def joiningLabel (s : Side) (k : ℕ) (p : PlannedBox (width l r s)) : Box :=
  .joining k (.side s (sideGap s p.a))

theorem joining_side_chunks (hl : 0 < l) (s : Side) (k : ℕ) (even : k % 2 = 0)
    (ps : List (PlannedBox (width l r s)))
    (shape : ∀ i : ℕ, ∀ h : i < ps.length, ps[i].a.val = k+i ∧ ps[i].b.val = k+i+1) :
    ∃ cs : List (Chunk l r), cs.map Chunk.label = ps.map (joiningLabel s k) ∧
      (∀ S : Square (l+r),
        execute BoxOp.action (cs.flatMap Chunk.ops) S =
          execute BoxOp.action ((ps.flatMap PlannedBox.ops).map (BoxOp.lift (sideWire l r s))) S) := by
  have ok (p : PlannedBox (width l r s)) (hp : p ∈ ps) :
      (joiningLabel s k p).Valid l r ∧
        (joiningLabel s k p).edge = .side s (sideGap s (LocalBox.ofPlanned p).a) ∧
        (LocalBox.ofPlanned p).a.val+1 = (LocalBox.ofPlanned p).b.val := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    obtain ⟨ha,hb⟩ := shape i hi
    have bound := ps[i].b.isLt
    exact ⟨⟨even,by unfold sideGap; omega,by unfold sideGap; omega⟩,rfl,by
      change ps[i].a.val+1 = ps[i].b.val
      omega⟩
  exact side_chunks hl s ps LocalBox.ofPlanned (joiningLabel s k) ok

theorem joining_side_order (s : Side) (k : ℕ) (ps : List (PlannedBox (width l r s)))
    (shape : ∀ i : ℕ, ∀ h : i < ps.length, ps[i].a.val = k+i ∧ ps[i].b.val = k+i+1) :
    (ps.map (joiningLabel s k)).Pairwise (fun a b => b.Before a) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij
  have hi' : i < ps.length := by simpa using hi
  have hj' : j < ps.length := by simpa using hj
  obtain ⟨ha,hb⟩ := shape i hi'
  obtain ⟨hc,hd⟩ := shape j hj'
  have b := ps[j].b.isLt
  simp only [List.getElem_map,joiningLabel,Box.Before,Edge.distance,sideGap]
  exact Or.inr ⟨trivial,Or.inl (by omega)⟩

theorem joining_round_chunks (hl : 0 < l) (hr : 0 < r)
    (w : CutRound l r) (even : w.kept % 2 = 0)
    (shape : w.Shape (joiningClock l r .left w.kept) (joiningClock l r .right w.kept)) :
    ∃ cs : List (Chunk l r),
      (∀ c ∈ cs, ∃ e, c.label = .joining w.kept e) ∧
      cs.Pairwise (fun a b => b.label.Before a.label) ∧
      ∀ S : Square (l+r),
        execute BoxOp.action (cs.flatMap Chunk.ops) S =
          execute BoxOp.action (w.ops4 hl hr ((Box.joining w.kept .center).clock l r)) S := by
  obtain ⟨kl,kr,_,_,left,right⟩ := shape
  have hleft (j : ℕ) (hj : j < w.left.length) :
      w.left[j].a.val = w.kept+j ∧ w.left[j].b.val = w.kept+j+1 :=
    ⟨(left j hj).1,(left j hj).2.1⟩
  have hright (j : ℕ) (hj : j < w.right.length) :
      w.right[j].a.val = w.kept+j ∧ w.right[j].b.val = w.kept+j+1 :=
    ⟨(right j hj).1,(right j hj).2.1⟩
  obtain ⟨ls,lsEq,lsAct⟩ := joining_side_chunks hl .left w.kept even w.left hleft
  obtain ⟨rs,rsEq,rsAct⟩ := joining_side_chunks hl .right w.kept even w.right hright
  let a : Fin (l+r) := Fin.castAdd r (⟨l-1,by omega⟩ : Fin l)
  let b : Fin (l+r) := Fin.natAdd l (⟨0,hr⟩ : Fin r)
  have ha : a.val = l-1 := rfl
  have hb : b.val = l-1+1 := by
    change l+0 = l-1+1
    omega
  let mid : Chunk l r := centerChunk w.kept ⟨even,kl,kr⟩ a b ha hb w.leftBit w.rightBit
  have midLabel : mid.label = .joining w.kept .center := rfl
  have lsLabel (c : Chunk l r) (h : c ∈ ls) :
      ∃ d, 0 < d ∧ c.label = .joining w.kept (.side .left d) := by
    have z : c.label ∈ ls.map Chunk.label := List.mem_map.mpr ⟨c,h,rfl⟩
    rw [lsEq] at z
    obtain ⟨p,_,e⟩ := List.mem_map.mp z
    refine ⟨sideGap .left p.a,?_ ,e.symm⟩
    have ev := c.valid
    rw [← e] at ev
    exact ev.2.1
  have rsLabel (c : Chunk l r) (h : c ∈ rs) :
      ∃ d, 0 < d ∧ c.label = .joining w.kept (.side .right d) := by
    have z : c.label ∈ rs.map Chunk.label := List.mem_map.mpr ⟨c,h,rfl⟩
    rw [rsEq] at z
    obtain ⟨p,_,e⟩ := List.mem_map.mp z
    refine ⟨sideGap .right p.a,?_ ,e.symm⟩
    have ev := c.valid
    rw [← e] at ev
    exact ev.2.1
  refine ⟨ls ++ rs ++ [mid],?_,?_,?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨d,_,e⟩ := lsLabel c h
        exact ⟨_,e⟩
      · obtain ⟨d,_,e⟩ := rsLabel c h
        exact ⟨_,e⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨_,midLabel⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨?_,?_,?_⟩,by simp,?_⟩
    · apply (List.pairwise_map (f := Chunk.label) (R := fun a b => b.Before a)).mp
      rw [lsEq]
      exact joining_side_order .left w.kept w.left hleft
    · apply (List.pairwise_map (f := Chunk.label) (R := fun a b => b.Before a)).mp
      rw [rsEq]
      exact joining_side_order .right w.kept w.right hright
    · intro x hx y hy
      obtain ⟨dx,_,xl⟩ := lsLabel x hx
      obtain ⟨dy,_,yr⟩ := rsLabel y hy
      rw [xl,yr]
      exact Or.inr ⟨rfl,Or.inr ⟨dy,dx,Or.inr ⟨rfl,rfl⟩⟩⟩
    · intro x hx y hy
      obtain rfl := List.mem_singleton.mp hy
      rw [midLabel]
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨d,pos,z⟩ := lsLabel x h
        rw [z]
        exact Or.inr ⟨rfl,Or.inl pos⟩
      · obtain ⟨d,pos,z⟩ := rsLabel x h
        rw [z]
        exact Or.inr ⟨rfl,Or.inl pos⟩
  · intro S
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      execute_append,lsAct,rsAct,CutRound.ops4,execute_lifted_flatMap_ops4]
    rfl
end LineReduction.GlobalTiming

/- FinalProof -/
open Matrix
namespace LineReduction
open GlobalTiming

theorem ccc2_solution : CCC2Statement := by
  apply balanced_suffices
  intro l r lr rl pos S sym tri
  by_cases hr : 0 < r
  · obtain ⟨L,P,R,hL,hP,hR,pack,e⟩ := tri
    have ready := ready_with_joining pos hr S sym L P R hL hP hR pack e
      (joiningClock l r .left) (joiningClock l r .right)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (by
        intro w even shape
        obtain ⟨cs,labs,ord,act⟩ := joining_round_chunks pos hr w even shape
        exact ⟨cs,ord,labs,fun X => (act X).trans (w.execute_ops4 pos hr 0 0 0 _ X)⟩)
    simpa [max_eq_left lr] using ready
  · have diag : ∀ i j : Fin (l+r), i ≠ j → S i j = 0 := by
      intro i j ne
      exact (ne (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
    simpa using add_diagonal (empty_graph (l+r) (2*(l+1))) sym diag
end LineReduction
