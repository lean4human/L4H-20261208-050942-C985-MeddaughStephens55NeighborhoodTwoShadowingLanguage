import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-!
Meddaugh–Stephens, arXiv:2509.04312v1, Question 5.5.
The two-sided word definitions and metric shadowing predicate are adapted from
TrureTuring (Apache-2.0), commit 3ce4a1dcbf904044db85d3f5f13d9a0ae92f5871,
D5/S1/Dynamics/Shadowing/LanguageCharacterization.lean and
D5/S1/Dynamics/Shadowing/LacunaryProgressionSubshift.lean.
-/

open Set Function SymbolicDynamics.FullShift

variable {A : Type*} [TopologicalSpace A]

/-- The forward shift on a subshift with natural or integer coordinates. -/
def MeddaughStephens55.shiftOne {G : Type*} [AddMonoid G] [OfNat G 1] (X : Subshift A G)
    (x : X.carrier) : X.carrier :=
  ⟨shift 1 x.1, X.mapsTo 1 x.2⟩

/-- Definition 2.1, with one nonempty set of at most two tracers at all times. -/
def MeddaughStephens55.NeighborhoodTwoShadowing {Y : Type*} [MetricSpace Y]
    (f : Y → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : ℕ → Y, (∀ i, dist (f (z i)) (z (i + 1)) < δ) →
    ∃ S : Finset Y, S.Nonempty ∧ S.card ≤ 2 ∧ Metric.diam (S : Set Y) < ε ∧
      ∀ i, Metric.infDist (z i) (f^[i] '' (S : Set Y)) < ε

/-- A word with coordinates in the finite integer interval `[a,b]`. -/
abbrev MeddaughStephens55.IntervalWord (A : Type*) (a b : ℤ) := Set.Icc a b → A

/-- Occurring words indexed by a prescribed interval. -/
def MeddaughStephens55.intervalLanguage (X : Subshift A ℤ) (a b : ℤ) : Set (IntervalWord A a b) :=
  Set.range fun x : X.carrier => fun j => x.1 j.1

open MeddaughStephens55

/-- The position of a centered coordinate in the word on `[-m,n+m]`. -/
def MeddaughStephens55.centeredIndex {k m n : ℕ} (hkm : k ≤ m) (i : Set.Icc (0 : ℕ) n)
    (j : Set.Icc (-(k : ℤ)) (k : ℤ)) : Set.Icc (-(m : ℤ)) ((n : ℤ) + m) :=
  ⟨(i.1 : ℤ) + j.1, by
    have hi := i.2.2
    have ⟨hj₁, hj₂⟩ := j.2
    exact ⟨by omega, by omega⟩⟩

/-- Every centered block of radius `m` through time `n` belongs to the language. -/
def MeddaughStephens55.LocallyAdmissible (X : Subshift A ℤ) (m n : ℕ)
    (w : IntervalWord A (-(m : ℤ)) ((n : ℤ) + m)) : Prop :=
  ∀ i : Set.Icc (0 : ℕ) n,
    (fun j => w (centeredIndex le_rfl i j)) ∈ intervalLanguage X (-(m : ℤ)) m

/-- One language word realizes the initial block and every selected positive-time block. -/
def MeddaughStephens55.AnchoredExtendible (X : Subshift A ℤ) (k m n : ℕ) (hkm : k ≤ m)
    (w : IntervalWord A (-(m : ℤ)) ((n : ℤ) + m)) (S : Set (Set.Icc (1 : ℕ) n)) : Prop :=
  ∃ u ∈ intervalLanguage X (-(k : ℤ)) ((n : ℤ) + k),
    (∀ j : Set.Icc (-(k : ℤ)) (k : ℤ),
      u (centeredIndex le_rfl ⟨0, by simp⟩ j) =
        w (centeredIndex hkm ⟨0, by simp⟩ j)) ∧
    ∀ i ∈ S, ∀ j : Set.Icc (-(k : ℤ)) (k : ℤ),
      u (centeredIndex le_rfl ⟨i.1, Nat.zero_le _, i.2.2⟩ j) =
        w (centeredIndex hkm ⟨i.1, Nat.zero_le _, i.2.2⟩ j)

/-- Each color class must be jointly extendible with the same initial block. -/
def MeddaughStephens55.AnchoredColoring (X : Subshift A ℤ) (N k m n : ℕ) (hkm : k ≤ m)
    (w : IntervalWord A (-(m : ℤ)) ((n : ℤ) + m)) : Prop :=
  ∃ color : Set.Icc (1 : ℕ) n → Fin N,
    ∀ c, AnchoredExtendible X k m n hkm w {i | color i = c}

/-- The local test radius is fixed before the length and the word are chosen. -/
def MeddaughStephens55.HasLanguageColoring (X : Subshift A ℤ) (N : ℕ) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, ∃ hkm : k ≤ m, ∀ n : ℕ,
    ∀ w : IntervalWord A (-(m : ℤ)) ((n : ℤ) + m),
      LocallyAdmissible X m n w → AnchoredColoring X N k m n hkm w

/-- A forward word with sites from zero through its final index. -/
abbrev MeddaughStephens55.PrefixWord (A : Type*) (last : ℕ) := Fin (last + 1) → A

/-- Every occurring forward word can be placed at the origin by shifting. -/
def MeddaughStephens55.prefixLanguage (X : Subshift A ℕ) (last : ℕ) :
    Set (PrefixWord A last) :=
  Set.range fun x : X.carrier => fun j => x.1 j.1

/-- The position of coordinate `j` of the block starting at time `i`. -/
def MeddaughStephens55.forwardIndex {k m n : ℕ} (hkm : k ≤ m)
    (i : Fin (n + 1)) (j : Fin (k + 1)) : Fin (n + m + 1) :=
  ⟨i.1 + j.1, by have := i.2; have := j.2; omega⟩

/-- For the forward shift, use the blocks on `[i,i+m]` and `[i,i+k]`. -/
def MeddaughStephens55.HasForwardLanguageColoring (X : Subshift A ℕ) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, ∃ hkm : k ≤ m, ∀ n : ℕ, ∀ w : PrefixWord A (n + m),
    (∀ i : Fin (n + 1), (fun j => w (forwardIndex le_rfl i j)) ∈ prefixLanguage X m) →
      ∃ color : Set.Icc (1 : ℕ) n → Fin 2,
        ∀ c, ∃ u ∈ prefixLanguage X (n + k),
          (∀ j : Fin (k + 1), u (forwardIndex le_rfl 0 j) = w (forwardIndex hkm 0 j)) ∧
          ∀ i : Set.Icc (1 : ℕ) n, color i = c → ∀ j : Fin (k + 1),
            let t : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_le i.2.2⟩
            u (forwardIndex le_rfl t j) = w (forwardIndex hkm t j)

/-- The language characterization in both settings of Section 2. -/
def wishpool_target_prop : Prop :=
  (∀ (A : Type) [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : Subshift A ℤ) (d : MetricSpace X.carrier),
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X.carrier) →
      letI := d
      NeighborhoodTwoShadowing (shiftOne X) ↔ HasLanguageColoring X 2) ∧
  (∀ (A : Type) [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : Subshift A ℕ) (d : MetricSpace X.carrier),
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X.carrier) →
      letI := d
      NeighborhoodTwoShadowing (shiftOne X) ↔ HasForwardLanguageColoring X)
