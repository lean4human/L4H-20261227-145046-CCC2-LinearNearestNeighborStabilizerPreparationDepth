import Mathlib

abbrev LinePauliIndex (n : ℕ) := Fin n ⊕ Fin n
abbrev LineTableau (n : ℕ) := Matrix (LinePauliIndex n) (LinePauliIndex n) (ZMod 2)

def lineWire {n : ℕ} : LinePauliIndex n → Fin n
  | .inl i => i
  | .inr i => i

def lineLocal {n : ℕ} (A : LineTableau n) : Prop :=
  A ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) ∧
    ∀ r c, lineWire r ≠ lineWire c → A r c = 0

def lineCnot {n : ℕ} (control target : Fin n) : LineTableau n :=
  1 + Matrix.single (Sum.inl target) (Sum.inl control) 1 +
    Matrix.single (Sum.inr control) (Sum.inr target) 1

def lineAdjacent {n : ℕ} (control target : Fin n) : Prop :=
  control.val + 1 = target.val ∨ target.val + 1 = control.val

def lineDisjoint {n : ℕ} (g h : Fin n × Fin n) : Prop :=
  g.1 ≠ h.1 ∧ g.1 ≠ h.2 ∧ g.2 ≠ h.1 ∧ g.2 ≠ h.2

def lineCnotLayer {n : ℕ} (A : LineTableau n) : Prop :=
  ∃ gates : List (Fin n × Fin n),
    (∀ p ∈ gates, lineAdjacent p.1 p.2) ∧ gates.Pairwise lineDisjoint ∧
      A = (gates.map (fun p => lineCnot p.1 p.2)).prod

def lineCircuit {n : ℕ} (initial : LineTableau n)
    (steps : List (LineTableau n × LineTableau n)) : LineTableau n :=
  steps.foldl (fun current step => step.2 * step.1 * current) initial

def lineSynthesizable {n : ℕ} (depth : ℕ) (U : LineTableau n) : Prop :=
  ∃ initial steps, lineLocal initial ∧
    steps.length ≤ depth ∧
    (∀ b ∈ steps, lineCnotLayer b.1 ∧ lineLocal b.2) ∧
    lineCircuit initial steps = U

def linePreservesZeroStateSubspace {n : ℕ} (W : LineTableau n) : Prop :=
  W ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) ∧
    ∀ i j : Fin n, W (Sum.inl i) (Sum.inr j) = 0

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → ∀ U : LineTableau n,
    U ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) →
    ∃ V W : LineTableau n, lineSynthesizable (n + (n + 1) / 2 + 3) V ∧
      linePreservesZeroStateSubspace W ∧ V = U * W
