-- trureturing-ref: 3ce4a1dcbf904044db85d3f5f13d9a0ae92f5871
import Target
import D5.S1.Dynamics.Shadowing.LanguageCharacterization

/-!
The forward metric-to-window argument is adapted from the two-sided argument
in the pinned TrureTuring module (Apache-2.0).
-/

open Set Function Filter SymbolicDynamics.FullShift MeddaughStephens55
open scoped Uniformity

variable {A : Type*}

private def PrefixAgrees (k : ℕ) (x y : ℕ → A) : Prop :=
  ∀ j ≤ k, x j = y j

private def ForwardWindowShadowing [TopologicalSpace A] (X : Subshift A ℕ) : Prop :=
  ∀ k, ∃ r, ∀ z : ℕ → X.carrier,
    (∀ i, PrefixAgrees r (shiftOne X (z i)).1 (z (i + 1)).1) →
    ∃ b : Fin 2 → X.carrier,
      (∀ c, PrefixAgrees k (b c).1 (z 0).1) ∧
      ∀ i, ∃ c, PrefixAgrees k ((shiftOne X)^[i] (b c)).1 (z i).1

private theorem prefix_entourage_basis [UniformSpace A] [DiscreteUniformity A]
    (X : Subshift A ℕ) (E : Set (X.carrier × X.carrier)) :
    E ∈ 𝓤 X.carrier ↔
      ∃ k : ℕ, ∀ x y : X.carrier, PrefixAgrees k x.1 y.1 → (x, y) ∈ E := by
  let W (j : ℕ) : Set ((ℕ → A) × (ℕ → A)) := {xy | xy.1 j = xy.2 j}
  have hU : 𝓤 (ℕ → A) = ⨅ j : ℕ, 𝓟 (W j) := by
    rw [Pi.uniformity]
    simp_rw [DiscreteUniformity.eq_principal_setRelId, Filter.comap_principal]
    rfl
  constructor
  · intro hE
    rw [uniformity_setCoe] at hE
    obtain ⟨S, hS, hSE⟩ := Filter.mem_comap.mp hE
    rw [hU] at hS
    obtain ⟨J, hJ, hJS⟩ := (hasBasis_iInf_principal_finite W).mem_iff.mp hS
    obtain ⟨k, hk⟩ := hJ.bddAbove
    refine ⟨k, fun x y hxy => hSE (hJS ?_)⟩
    exact Set.mem_iInter₂.mpr fun j hj => hxy j (hk hj)
  · rintro ⟨k, hk⟩
    have hW (j : ℕ) : W j ∈ 𝓤 (ℕ → A) :=
      (Pi.uniformContinuous_proj (fun _ : ℕ => A) j)
        (DiscreteUniformity.relId_mem_uniformity A)
    have hJ := (Filter.biInter_mem (Set.finite_Iic k)).mpr
      (fun j _ => hW j)
    rw [uniformity_setCoe]
    refine Filter.mem_comap.mpr ⟨_, hJ, ?_⟩
    rintro ⟨x, y⟩ hxy
    exact hk x y fun j hj => Set.mem_iInter₂.mp hxy j hj

variable [TopologicalSpace A]

/-- Prefix agreement gives a uniform basis for any compatible metric on
a forward subshift over a finite discrete alphabet. -/
private theorem forward_metric_window_controls [DiscreteTopology A] [Finite A]
    (X : Subshift A ℕ) (d : MetricSpace X.carrier)
    (hd : d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X.carrier)) :
    let := d
    (∀ k : ℕ, ∃ ε > 0, ∀ x y : X.carrier,
      dist x y < ε → PrefixAgrees k x.1 y.1) ∧
    (∀ ε > 0, ∃ k : ℕ, ∀ x y : X.carrier,
      PrefixAgrees k x.1 y.1 → dist x y < ε) := by
  let : UniformSpace A :=
    (⊥ : UniformSpace A).replaceTopology
      ((inferInstance : DiscreteTopology A).eq_bot.trans UniformSpace.toTopologicalSpace_bot.symm)
  let U : UniformSpace X.carrier := inferInstance
  let : CompactSpace X.carrier := isCompact_iff_compactSpace.mp X.isClosed.isCompact
  have hCompact : @CompactSpace X.carrier d.toUniformSpace.toTopologicalSpace := by
    rw [hd]
    infer_instance
  have hFilter : @uniformity X.carrier d.toUniformSpace = @uniformity X.carrier U := by
    rw [← @nhdsSet_diagonal_eq_uniformity _ d.toUniformSpace hCompact,
      ← @nhdsSet_diagonal_eq_uniformity _ U inferInstance]
    have hTop : d.toUniformSpace.toTopologicalSpace = U.toTopologicalSpace := hd
    exact congrArg (fun t : TopologicalSpace X.carrier =>
      @nhdsSet _ (@instTopologicalSpaceProd _ _ t t) (diagonal X.carrier)) hTop
  let := d
  constructor
  · intro k
    let E : Set (X.carrier × X.carrier) := {xy | PrefixAgrees k xy.1.1 xy.2.1}
    have hE : E ∈ @uniformity X.carrier d.toUniformSpace := by
      rw [hFilter]
      exact (prefix_entourage_basis X E).mpr ⟨k, fun _ _ h => h⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hE
    exact ⟨ε, hε, fun _ _ h => hsub h⟩
  · intro ε hε
    let E : Set (X.carrier × X.carrier) := {xy | dist xy.1 xy.2 < ε}
    have hE : E ∈ @uniformity X.carrier d.toUniformSpace := Metric.dist_mem_uniformity hε
    rw [hFilter] at hE
    exact (prefix_entourage_basis X E).mp hE

private theorem forward_metric_iff_windowShadowing [DiscreteTopology A] [Finite A]
    (X : Subshift A ℕ) (d : MetricSpace X.carrier)
    (hd : d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X.carrier)) :
    let := d
    NeighborhoodTwoShadowing (shiftOne X) ↔ ForwardWindowShadowing X := by
  classical
  have controls := forward_metric_window_controls X d hd
  let := d
  obtain ⟨hSmall, hLarge⟩ := controls
  constructor
  · intro h k
    obtain ⟨ε, hε, hεk⟩ := hSmall k
    obtain ⟨δ, hδ, hTrace⟩ := h ε hε
    obtain ⟨r, hr⟩ := hLarge δ hδ
    refine ⟨r, fun z hz => ?_⟩
    obtain ⟨s, hs, hcard, hdiam, hClose⟩ := hTrace z (fun i => hr _ _ (hz i))
    have ⟨default, hdefault⟩ := hs
    let tracer (c : Fin 2) : s :=
      if hc : c.1 < s.card then s.equivFin.symm ⟨c.1, hc⟩ else ⟨default, hdefault⟩
    have hSurj : Surjective tracer := by
      intro a
      let j := s.equivFin a
      refine ⟨⟨j.1, j.2.trans_le hcard⟩, ?_⟩
      simpa only [tracer, dite_eq_left j.2] using s.equivFin.symm_apply_apply a
    have hAt (i : ℕ) : ∃ a : s, PrefixAgrees k ((shiftOne X)^[i] a.1).1 (z i).1 := by
      obtain ⟨_, ⟨a, ha, rfl⟩, hdist⟩ :=
        (Metric.infDist_lt_iff (hs.to_set.image _)).mp (hClose i)
      exact ⟨⟨a, ha⟩, hεk _ _ (by simpa only [dist_comm] using hdist)⟩
    obtain ⟨a₀, ha₀⟩ := hAt 0
    refine ⟨fun c => (tracer c).1, ?_, ?_⟩
    · intro c j hj
      have hPair := Metric.dist_le_diam_of_mem s.finite_toSet.isBounded
        (tracer c).2 a₀.2
      exact (hεk _ _ (hPair.trans_lt hdiam) j hj).trans (ha₀ j hj)
    · intro i
      obtain ⟨a, ha⟩ := hAt i
      obtain ⟨c, rfl⟩ := hSurj a
      exact ⟨c, ha⟩
  · intro h ε hε
    obtain ⟨k, hk⟩ := hLarge (ε / 2) (by positivity)
    obtain ⟨r, hTrace⟩ := h k
    obtain ⟨δ, hδ, hδr⟩ := hSmall r
    refine ⟨δ, hδ, fun z hz => ?_⟩
    obtain ⟨b, hb₀, hb⟩ := hTrace z (fun i => hδr _ _ (hz i))
    let s := Finset.univ.image b
    have hs : s.Nonempty := ⟨b 0, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    refine ⟨s, hs, Finset.card_image_le.trans_eq (by simp), ?_, ?_⟩
    · refine (Metric.diam_le_of_forall_dist_le_of_nonempty hs.to_set ?_).trans_lt
        (show ε / 2 < ε by linarith)
      intro x hx y hy
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hy
      exact (hk _ _ (fun j hj => (hb₀ c j hj).trans (hb₀ c' j hj).symm)).le
    · intro i
      obtain ⟨c, hc⟩ := hb i
      apply (Metric.infDist_lt_iff (hs.to_set.image _)).mpr
      refine ⟨(shiftOne X)^[i] (b c), ⟨b c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩,
        rfl⟩, ?_⟩
      rw [dist_comm]
      exact (hk _ _ hc).trans (by linarith)

private theorem forward_shift_iterate (X : Subshift A ℕ) (x : X.carrier) (i j : ℕ) :
    ((shiftOne X)^[i] x).1 j = x.1 (i + j) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply']
    calc
      ((shiftOne X)^[i] x).1 (1 + j) = x.1 (i + (1 + j)) := ih (1 + j)
      _ = x.1 (i.succ + j) := by rw [Nat.succ_eq_add_one, Nat.add_assoc]

private theorem forwardColoring_of_windowShadowing {X : Subshift A ℕ}
    (h : ForwardWindowShadowing X) : HasForwardLanguageColoring X := by
  classical
  intro k
  obtain ⟨r, hTrace⟩ := h k
  let m := max k (r + 1)
  have hkm : k ≤ m := le_max_left _ _
  have hrm : r + 1 ≤ m := le_max_right _ _
  refine ⟨m, hkm, ?_⟩
  intro n w hw
  have hReal (i : Fin (n + 1)) :
      ∃ x : X.carrier, ∀ j : Fin (m + 1), x.1 j.1 = w (forwardIndex le_rfl i j) := by
    obtain ⟨x, hx⟩ := hw i
    exact ⟨x, congrFun hx⟩
  choose x hx using hReal
  let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let z (i : ℕ) : X.carrier :=
    if hi : i ≤ n then x ⟨i, Nat.lt_succ_of_le hi⟩ else (shiftOne X)^[i - n] (x last)
  have hz (i : Fin (n + 1)) : z i.1 = x i :=
    dite_eq_left (Nat.le_of_lt_succ i.2)
  have hError (i : ℕ) : PrefixAgrees r (shiftOne X (z i)).1 (z (i + 1)).1 := by
    by_cases hi : i < n
    · intro j hj
      rw [hz ⟨i, by omega⟩, hz ⟨i + 1, by omega⟩]
      change (x _).1 (1 + j) = (x _).1 j
      rw [hx _ ⟨1 + j, by omega⟩, hx _ ⟨j, by omega⟩]
      congr 1
      apply Fin.ext
      change i + (1 + j) = i + 1 + j
      omega
    · have htail (t : ℕ) (ht : n ≤ t) : z t = (shiftOne X)^[t - n] (x last) := by
        by_cases htn : t = n
        · subst t
          simp [z, last]
        · exact dite_eq_right (by omega)
      have hstep : i + 1 - n = i - n + 1 := by omega
      rw [htail i (by omega), htail (i + 1) (by omega), hstep, iterate_succ_apply']
      exact fun _ _ => rfl
  obtain ⟨b, hb₀, hb⟩ := hTrace z hError
  choose color hcolor using fun i : Set.Icc (1 : ℕ) n => hb i.1
  have hRead (i : Fin (n + 1)) (j : Fin (k + 1)) :
      (z i.1).1 j.1 = w (forwardIndex hkm i j) := by
    rw [hz i]
    have := j.2
    exact hx i ⟨j.1, by omega⟩
  refine ⟨color, fun c => ⟨fun j => (b c).1 j.1, ⟨b c, rfl⟩, ?_, ?_⟩⟩
  · intro j
    simpa only [forwardIndex, Fin.val_zero, zero_add] using
      (hb₀ c j.1 (Nat.le_of_lt_succ j.2)).trans (hRead 0 j)
  · intro i hi j
    have hj := hcolor i j.1 (Nat.le_of_lt_succ j.2)
    rw [hi, forward_shift_iterate] at hj
    exact hj.trans (hRead ⟨i.1, Nat.lt_succ_of_le i.2.2⟩ j)

private theorem forwardWindowShadowing_of_coloring [DiscreteTopology A] [Finite A]
    {X : Subshift A ℕ} (h : HasForwardLanguageColoring X) : ForwardWindowShadowing X := by
  classical
  intro k
  obtain ⟨m, hkm, hColor⟩ := h k
  refine ⟨m, ?_⟩
  intro z hz
  let glued := D5.S1.Dynamics.Shadowing.diagonalSplice (fun i => (z i).1)
  have hGlued (i j : ℕ) (hj : j ≤ m) : glued (i + j) = (z i).1 j :=
    D5.S1.Dynamics.Shadowing.diagonal_splice_overlap (fun i => (z i).1) m
      (fun i j hj => by simpa [shiftOne, Nat.add_comm] using hz i j hj) i j (by omega)
  let admissible (n : ℕ) : Set (Fin 2 → X.carrier) := {b |
    (∀ c, PrefixAgrees k (b c).1 (z 0).1) ∧
    ∀ i ≤ n, ∃ c, PrefixAgrees k ((shiftOne X)^[i] (b c)).1 (z i).1}
  have hNonempty (n : ℕ) : (admissible n).Nonempty := by
    let w : PrefixWord A (n + m) := fun j => glued j.1
    obtain ⟨color, hWitness⟩ := hColor n w
      (fun i => ⟨z i.1, funext fun j => (hGlued i.1 j.1 (Nat.le_of_lt_succ j.2)).symm⟩)
    have hPoint (c : Fin 2) :
        ∃ b : X.carrier, PrefixAgrees k b.1 (z 0).1 ∧
          ∀ i : Set.Icc (1 : ℕ) n, color i = c →
            PrefixAgrees k ((shiftOne X)^[i.1] b).1 (z i.1).1 := by
      obtain ⟨_, ⟨b, rfl⟩, hAnchor, hClass⟩ := hWitness c
      refine ⟨b, ?_, ?_⟩
      · intro j hj
        have hEq : b.1 j = glued j := by
          simpa only [forwardIndex, Fin.val_zero, zero_add, w] using
            hAnchor ⟨j, Nat.lt_succ_of_le hj⟩
        exact hEq.trans (by simpa using hGlued 0 j (hj.trans hkm))
      · intro i hi j hj
        rw [forward_shift_iterate]
        exact (hClass i hi ⟨j, Nat.lt_succ_of_le hj⟩).trans (hGlued i.1 j (hj.trans hkm))
    choose b hAnchor hClass using hPoint
    refine ⟨b, hAnchor, ?_⟩
    intro i hi
    by_cases hZero : i = 0
    · subst i
      exact ⟨0, hAnchor 0⟩
    · let t : Set.Icc (1 : ℕ) n := ⟨i, by omega, hi⟩
      exact ⟨color t, hClass (color t) t rfl⟩
  have hClosedWindow (i : ℕ) (c : Fin 2) :
      IsClosed {b : Fin 2 → X.carrier |
        PrefixAgrees k ((shiftOne X)^[i] (b c)).1 (z i).1} := by
    simp only [PrefixAgrees, forward_shift_iterate, Set.ofPred_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    have hEval : Continuous (fun b : Fin 2 → X.carrier => (b c).1 (i + j)) :=
      (continuous_apply _).comp (continuous_subtype_val.comp (continuous_apply c))
    exact (isClosed_discrete ({(z i).1 j} : Set A)).preimage hEval
  have hClosed (n : ℕ) : IsClosed (admissible n) := by
    simp only [admissible, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
    exact (isClosed_iInter fun c => by simpa using hClosedWindow 0 c).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iUnion_of_finite (hClosedWindow i))
  let : CompactSpace X.carrier := isCompact_iff_compactSpace.mp X.isClosed.isCompact
  have hNested (n : ℕ) : admissible (n + 1) ⊆ admissible n :=
    fun _ hb => ⟨hb.1, fun i hi => hb.2 i (hi.trans (Nat.le_succ _))⟩
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    admissible hNested hNonempty (hClosed 0).isCompact hClosed
  have hAll : ∀ n, b ∈ admissible n := Set.mem_iInter.mp hb
  exact ⟨b, (hAll 0).1, fun i => (hAll i).2 i le_rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro A _ _ _ X d hd
    exact D5.S1.Dynamics.Shadowing.LanguageCharacterization.neighborhoodFiniteShadowing_iff_languageColoring
      X d hd 2 (by decide)
  · intro A _ _ _ X d hd
    exact (forward_metric_iff_windowShadowing X d hd).trans
      ⟨forwardColoring_of_windowShadowing, forwardWindowShadowing_of_coloring⟩
