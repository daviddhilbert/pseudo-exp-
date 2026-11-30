module

public import PseudoExpSection4.Lemma417Full
public import PseudoExpSection4.DimGraded

/-!
# Contraction steps and dimension

For `A ⊆ VF^{n₀+1} × KΔ^m` and a contraction step, the points of the contracted set whose new flag
is `1` (the contracted coordinate is not frozen) lie over a set `E ⊆ VF^{n₀}` with
`dim E + 1 ≤ dim(pr_VF A)` (`Hyp4X.projDim_flag_one`).

The proof is a rank argument with Section 2's toolkit: a generic point `a` of `E` has `dim E`
coordinates independent over the parameters (`exists_indep`); over `a` the image of the fiber
contains a polydisc whose contracted coordinate ranges over an open interval, which has a point
`t` outside `cl(S₀ ∪ a)` (`exists_mem_Ioo_not_mem_dclKΔ`); its preimage `(a, s, ·)` has `s` outside
`cl(S₀ ∪ a)`, since `t` is a definable function of it (`mem_dclKΔ_of_unique`); so `(a, s)` has
`dim E + 1` independent coordinates, and the rank bound (`indep_le_projectionDimension`) concludes.

* `vfProj A`: the projection of `A` to its `VF`-coordinates.
* `projectionDimension_image_init`: dropping the last coordinate does not raise the dimension.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- The projection of `A ⊆ VF^n × KΔ^m` to its `VF`-coordinates. -/
def vfProj {n m : ℕ} (A : Set (Fin (n + m) → M)) : Set (Fin n → M) := {a | (vfib A a).Nonempty}

theorem tkDef_vfProj {n m : ℕ} {A : Set (Fin (n + m) → M)} (hA : D.TKDef S A) :
    D.TKDef S (vfProj A) := by
  have hm : D.TKFunV S fun v : Fin n ⊕ Fin m → M =>
      (Fin.append (v ∘ Sum.inl) (v ∘ Sum.inr) : Fin (n + m) → M) := by
    refine tkFunV_of_coords fun z => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) z
    · simp only [Fin.append_left]; exact tkFun1_var _
    · simp only [Fin.append_right]; exact tkFun1_var _
  refine (tkDef_exists (R := fun (a : Fin n → M) (c : Fin m → M) => Fin.append a c ∈ A)
    (hm.preimage hA)).congr ?_
  ext a
  simp only [vfProj, Set.mem_ofPred_eq, vfib]
  rfl

theorem vfProj_mono {n m : ℕ} {A B : Set (Fin (n + m) → M)} (h : A ⊆ B) : vfProj A ⊆ vfProj B :=
  fun _ ⟨c, hc⟩ => ⟨c, h hc⟩

theorem projectionDimension_image_init {n : ℕ} (X : Set (Fin (n + 1) → M)) :
    projectionDimension ((fun x : Fin (n + 1) → M => Fin.init x) '' X) ≤ projectionDimension X := by
  rcases Set.eq_empty_or_nonempty ((fun x : Fin (n + 1) → M => Fin.init x) '' X) with h | h
  · rw [h, projectionDimension_eq_zero_of_subsingleton Set.subsingleton_empty]
    exact Nat.zero_le _
  · obtain ⟨e, he⟩ := hasInteriorProjection_projectionDimension h
    refine le_projectionDimension ⟨e.trans Fin.castSuccEmb, ?_⟩
    have himg : coordinateProjection (e.trans Fin.castSuccEmb) '' X =
        coordinateProjection e '' ((fun x : Fin (n + 1) → M => Fin.init x) '' X) := by
      rw [Set.image_image]
      rfl
    rw [himg]
    exact he

theorem vfProj_contr_subset {n₀ m r : ℕ} (A : Set (Fin (n₀ + 1 + m) → M))
    (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)) :
    vfProj (D.contr A g h) ⊆ (fun x : Fin (n₀ + 1) → M => Fin.init x) '' vfProj A := by
  rintro a ⟨z, hz⟩
  rw [vfib_contr] at hz
  obtain ⟨w, ⟨y, hy, -⟩, -⟩ := hz
  exact ⟨Fin.snoc a (y 0), ⟨Fin.tail y, hy⟩, by simp⟩

/-- **A flag `1` raises the dimension.** The points of the contracted set with new flag `1` lie
over a set `E` with `dim E + 1 ≤ dim(pr_VF A)`. -/
theorem Hyp4X.projDim_flag_one (H : D.Hyp4X S) (hd : D.DimHyp) {n₀ m r : ℕ}
    {A : Set (Fin (n₀ + 1 + m) → M)} (hA : D.TKDef S A) (hK : D.KTail A)
    {g : (Fin n₀ → M) → (Fin (m + 1) → M) → M}
    {h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)} (hstep : D.IsStep S A g h)
    (hne : (vfProj (tsl (D.contr A g h) (Fin.last (m + 1 + r)) {1})).Nonempty) :
    projectionDimension (vfProj (tsl (D.contr A g h) (Fin.last (m + 1 + r)) {1})) + 1 ≤
      projectionDimension (vfProj A) := by
  classical
  set Eset := vfProj (tsl (D.contr A g h) (Fin.last (m + 1 + r)) {1}) with hEset
  have hstar : D.MaxIdealNotInDcl := hd.star
  have hrank : D.VFDimRankBound := hd.rank
  have hS1 : (1 : M) ∈ S := one_mem_of_closed H.closed
  have hV1 : D.TKDef S {u : Fin 1 → M | u 0 ∈ ({1} : Set M)} :=
    tkDef_eq (tkFun1_var 0) (tkFun1_const hS1)
  have hE : D.TKDef S Eset := tkDef_vfProj (tkDef_tsl (tkDef_contr hA hstep) _ hV1)
  have hPA : D.TKDef S (vfProj A) := tkDef_vfProj hA
  have hG : D.TKDef S {v : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + r) → M |
      v ∘ Sum.inr = (fun x : Fin (n₀ + (m + 1)) → M =>
        stepMap g h (fun j => x (Fin.castAdd (m + 1) j)) (fun l => x (Fin.natAdd n₀ l)))
          (v ∘ Sum.inl)} := hstep.tkFun
  -- finitely many parameters
  obtain ⟨S1, hS1f, -, hS1d⟩ := exists_finite_params hE
  obtain ⟨S2, hS2f, -, hS2d⟩ := exists_finite_params hPA
  obtain ⟨S3, hS3f, -, hS3d⟩ := exists_finite_params hG
  set S0 := S1 ∪ S2 ∪ S3
  have hS0f : S0.Finite := (hS1f.union hS2f).union hS3f
  have hPA0 : (letI := D.toLTKStructure; S0.Definable (LTK L) (vfProj A)) :=
    (letI := D.toLTKStructure; hS2d.mono (fun x hx => Or.inl (Or.inr hx) : S2 ⊆ S0))
  have hG0 := (letI := D.toLTKStructure; hS3d.mono (fun x hx => Or.inr hx : S3 ⊆ S0))
  -- a generic point of `E`
  obtain ⟨a, haE, e, hind⟩ := D.exists_indep hstar hS0f hne
  obtain ⟨z, hz⟩ := haE
  obtain ⟨hzc, hz1⟩ := hz
  have hzc' : (fun l => (Fin.append a z : Fin (n₀ + (m + 1 + r + 1)) → M) (Fin.natAdd n₀ l)) ∈
      D.cfib A g h fun j => (Fin.append a z : Fin (n₀ + (m + 1 + r + 1)) → M)
        (Fin.castAdd (m + 1 + r + 1) j) := hzc
  simp only [Fin.append_left, Fin.append_right] at hzc'
  have hz1' : z (Fin.last (m + 1 + r)) = 1 :=
    (Fin.append_right a z (Fin.last (m + 1 + r))).symm.trans hz1
  obtain ⟨w, ⟨y, hy, rfl⟩, hwz⟩ := hzc'
  set X := stepMap g h a '' fib1 A a with hX
  set o : Fin (m + 1 + r) := Fin.castAdd r 0
  have hflag : D.flag0 X o (stepMap g h a y) = 1 := by
    rw [← cmap0_last, hwz]; exact hz1'
  have hnotfrozen : o ∉ D.frozen X (D.lgv (stepMap g h a y)) := by
    intro hfz
    simp only [flag0, if_pos hfz] at hflag
    exact zero_ne_one hflag
  set w := stepMap g h a y with hwdef
  have hwX : w ∈ X := ⟨y, hy, rfl⟩
  obtain ⟨F, hF⟩ := hstep.pb a w hwX
  have hoF : o ∉ F := by
    intro hoF
    refine hnotfrozen fun z' hz' hl => ?_
    have : z' ∈ D.lgFiber X (D.lgv w) := ⟨hz', hl⟩
    rw [hF] at this
    exact this.2 o hoF
  have hwo : w o ≠ 0 := by
    intro h0
    refine hnotfrozen fun z' hz' hl => ?_
    have h1 := congrFun hl o
    simp only [lgv, h0, D.lg_zero] at h1 ⊢
    exact (D.lg_eq_zero_iff).mp h1
  -- a point of the rv-disc outside the closure
  obtain ⟨ε, hε, hdisc⟩ := exists_Ioo_subset_disc (D := D) hwo
  have hfin : (S0 ∪ Set.range a).Finite := hS0f.union (Set.finite_range a)
  obtain ⟨t, ht1, ht2, htcl⟩ := D.exists_mem_Ioo_not_mem_dclKΔ hstar hfin (by linarith :
    w o - ε < w o + ε)
  have hlt : D.lg t = D.lg (w o) := hdisc ⟨ht1, ht2⟩
  set w' := Function.update w o t
  have hw'X : w' ∈ X := by
    have : w' ∈ D.rvPolydisc (D.lgv w) F := by
      refine ⟨funext fun i => ?_, fun i hi => ?_⟩
      · by_cases hio : i = o
        · subst hio; simp only [lgv, w', Function.update_self]; exact hlt
        · simp only [lgv, w', Function.update_of_ne hio]
      · have hio : i ≠ o := fun e => hoF (e ▸ hi)
        simp only [w', Function.update_of_ne hio]
        have hwP : w ∈ D.lgFiber X (D.lgv w) := ⟨hwX, rfl⟩
        rw [hF] at hwP
        exact hwP.2 i hi
    rw [← hF] at this
    exact this.1
  obtain ⟨y', hy', hy'e⟩ := hw'X
  have hgt : g a y' = t := by
    have := congrFun hy'e o
    simpa [w', stepMap, stepF, o, Fin.append_left] using this
  -- the coordinate `s = y' 0` is outside the closure
  have hs : y' 0 ∉ D.dclKΔ (S0 ∪ Set.range a) := by
    intro hs
    set x' : Fin (n₀ + (m + 1)) → M := Fin.append a y'
    have hx'cl : Set.range x' ⊆ D.dclKΔ (S0 ∪ Set.range a) := by
      rintro _ ⟨q, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun l => ?_) q
      · simp only [x', Fin.append_left]
        exact D.subset_dclKΔ _ (Or.inr ⟨i, rfl⟩)
      · simp only [x', Fin.append_right]
        refine Fin.cases ?_ (fun l => ?_) l
        · exact hs
        · exact D.KΔ_subset_dclKΔ _ (hK (Fin.snoc a (y' 0)) (Fin.tail y') hy' l)
    have huniq : ∀ v', (Sum.elim x' v' : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + r) → M) ∈
        {v : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + r) → M | v ∘ Sum.inr =
          (fun x : Fin (n₀ + (m + 1)) → M => stepMap g h (fun j => x (Fin.castAdd (m + 1) j))
            (fun l => x (Fin.natAdd n₀ l))) (v ∘ Sum.inl)} ↔ v' = w' := by
      intro v'
      simp only [Set.mem_ofPred_eq, Sum.elim_comp_inr, Sum.elim_comp_inl, x', Fin.append_left,
        Fin.append_right]
      rw [hy'e]
    have htw : w' o ∈ D.dclKΔ (S0 ∪ Set.range x') :=
      mem_dclKΔ_of_unique H.tconvex H.res H.val hrank hS0f hG0 huniq o
    have : w' o = t := by simp [w']
    rw [this] at htw
    refine htcl ?_
    have hle : D.dclKΔ (S0 ∪ Set.range x') ≤ D.dclKΔ (S0 ∪ Set.range a) := by
      refine D.dclKΔ_le ?_
      rintro q (hq | hq)
      · exact D.subset_dclKΔ _ (Or.inl hq)
      · exact hx'cl hq
    exact hle htw
  -- the point `(a, s)` of `pr_VF A` has `dim E + 1` independent coordinates
  have hv : (Fin.snoc a (y' 0) : Fin (n₀ + 1) → M) ∈ vfProj A := ⟨Fin.tail y', hy'⟩
  have hind' : D.Indep S0 ((Fin.snoc a (y' 0) : Fin (n₀ + 1) → M) ∘
      (Fin.snoc (fun i => (e i).castSucc) (Fin.last n₀) :
        Fin (projectionDimension Eset + 1) → Fin (n₀ + 1))) := by
    have hcomp : (Fin.snoc a (y' 0) : Fin (n₀ + 1) → M) ∘
        (Fin.snoc (fun i => (e i).castSucc) (Fin.last n₀) :
          Fin (projectionDimension Eset + 1) → Fin (n₀ + 1)) =
        Fin.snoc (a ∘ e) (y' 0) := by
      funext q
      induction q using Fin.lastCases with
      | last => simp
      | cast q => simp
    rw [hcomp]
    refine hind.snoc fun hmem => hs (D.dclKΔ_mono ?_ hmem)
    rintro q (hq | ⟨i, rfl⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨e i, rfl⟩
  exact indep_le_projectionDimension H.tconvex H.res H.val hrank hS0f hPA0 hv le_rfl _ hind'

end TKVFModel

end PseudoExp.Section2
