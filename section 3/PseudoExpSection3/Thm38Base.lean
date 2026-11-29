module

public import PseudoExpSection3.Thm38One

/-!
# Theorem 3.8, base case `n = 1`: assembly

* `fiber_singleton`: after the separation of `ran λ`, every point of `T(ran λ)` is by itself the
  trace of `T(𝔭)` on its `rv`-fiber (the paper: `T(ran λ)` has dimension `0`).
* `Hyp34.base`: the base case, as a sequence of special bijections on `A = R(𝔭)`.
* `theorem_3_8_base`: the statement, with one special bijection in append form.
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

theorem pad_zero_comp {ℓ L₂ : ℕ} (a : M) :
    SignedValuedData.pad (M := M) (0 : Fin (ℓ + L₂) → M) a ∘ eSl ℓ L₂ =
      padPt L₂ (padPt ℓ (fun _ : Fin 1 => a)) := by
  have h := pad_append_comp (M := M) (m := ℓ) (L := L₂) (0 : Fin ℓ → M) a
  rw [fin_append_zero] at h
  exact h

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M}

theorem lgv_comp_equiv_iff {N N' : ℕ} (e : Fin N' ≃ Fin N) (f f' : Fin N → M) :
    D.lgv (f ∘ e) = D.lgv (f' ∘ e) ↔ D.lgv f = D.lgv f' := by
  refine ⟨fun h => funext fun q => ?_, fun h => by rw [lgv_comp, lgv_comp, h]⟩
  have := congrFun h (e.symm q)
  simpa [lgv] using this

/-- **Dimension 0.** Let `Tc` be a special bijection on the disc `𝔭`, after which membership in
`ran λ` depends only on the polydisc. Then every point of `Tc(ran λ)` is by itself the trace of
`Tc(𝔭)` on its `rv`-fiber. Otherwise that trace would be an open disc inside `ran λ`, hence inside
`dcl_T(K ∪ Δ ∪ s₀)` for a finite `s₀`, and so would be the maximal ideal, against statement (*). -/
theorem fiber_singleton (H : D.Hyp34 S) (hcont : TermContinuity hT) {w : M} (hw : w ∈ D.KΔ)
    {m L₁ : ℕ} {Xd : Set (Fin 1 → M)} (hXdS : D.TKDef S Xd) (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w)
    {Tp : List (SComp M (1 + m + L₁))} (hTp : D.Valid S (padTo L₁ (D.prodK Xd m)) Tp)
    {N : ℕ} {Tc : List (SComp M (N + 1))} (hTc : D.GeoValid (D.padSet (0 : Fin N → M) w) Tc)
    (hsepF : ∀ a ∈ D.disc w, ∀ a' ∈ D.disc w,
      D.lgv (D.chainFun Tc (pad 0 a)) = D.lgv (D.chainFun Tc (pad 0 a')) →
      (a ∈ D.focusSet w Tp ↔ a' ∈ D.focusSet w Tp))
    {a₀ : M} (ha₀ : a₀ ∈ D.disc w) (ha₀F : a₀ ∈ D.focusSet w Tp) :
    ∀ a ∈ D.disc w, D.lgv (D.chainFun Tc (pad 0 a)) = D.lgv (D.chainFun Tc (pad 0 a₀)) →
      a = a₀ := by
  obtain ⟨s₀, -, hXs, hcs⟩ := exists_finset_params hTp hXdS
  have hk : ∀ j, D.lg ((0 : Fin N → M) j) = (0 : Fin N → M) j := fun j => by simp [D.lg_zero]
  rcases preimage_fiber_cases hk hw hTc ha₀ with hsing | ⟨c₀, v, hv0, hZ⟩
  · exact hsing
  exfalso
  have hZF : ∀ a, |D.vv (a - c₀)| < |D.vv v| → a ∈ (D.dclKΔ s₀ : Set M) := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := (hZ a).mpr ha
    exact focusSet_subset_dclKΔ H hXd hTp hXs hcs ((hsepF a ha1 a₀ ha₀ ha2).mpr ha₀F)
  obtain ⟨ε, hε, hεn⟩ := H.maxIdealNotInDcl hcont s₀ s₀.finite_toSet
  have hvpos : 0 < |D.vv v| := abs_pos.mpr (D.vv_ne_zero v hv0)
  have hc₀ : c₀ ∈ (D.dclKΔ s₀ : Set M) := hZF c₀ (by rwa [sub_self, D.vv_zero, abs_zero])
  have hlgv0 : D.lg v ≠ 0 := D.lg_ne_zero hv0
  have he : c₀ + ε * D.lg v ∈ (D.dclKΔ s₀ : Set M) := by
    refine hZF _ ?_
    rw [add_sub_cancel_left, D.abs_vv_mul, D.toSignedValuedData.abs_vv_lg]
    calc |D.vv ε| * |D.vv v| < 1 * |D.vv v| := mul_lt_mul_of_pos_right hε hvpos
      _ = |D.vv v| := one_mul _
  have hC : LClosed L (D.dclKΔ s₀ : Set M) := lClosed_closure _
  have hlg : D.lg v ∈ (D.dclKΔ s₀ : Set M) := D.KΔ_subset_dclKΔ _ (D.lg_mem_KΔ v)
  have hε' : ε = (c₀ + ε * D.lg v - c₀) / D.lg v := by field_simp; ring
  exact hεn (hε' ▸ LClosed.div_mem D.interprets_terms hC
    (LClosed.sub_mem D.interprets_terms hC he hc₀) hlg)

/-- **Theorem 3.8, base case**, as a sequence of special bijections. -/
theorem Hyp34.base (H : D.Hyp34 S) (hcont : TermContinuity hT) {w : M} (hw : w ∈ D.KΔ)
    {Xd : Set (Fin 1 → M)} (hXdS : D.TKDef S Xd) (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w)
    {ℓ : ℕ} {R : List (SComp M (1 + ℓ))} (hR : D.Valid S (padTo ℓ Xd) R)
    {m : ℕ} {τ : (Fin (1 + m) → M) → M} (hτ : D.TKFun1 S τ) :
    ∃ (K' : ℕ) (Y : Set (Fin K' → M)) (φ : (Fin (1 + ℓ) → M) → (Fin K' → M)),
      D.Reach S (D.chainFun R '' padTo ℓ Xd) Y φ ∧
      ∀ c : Fin m → M, (∀ j, D.lg (c j) = c j) → ∀ x ∈ Xd, ∀ x' ∈ Xd,
        D.lgv (φ (D.chainFun R (padPt ℓ x))) = D.lgv (φ (D.chainFun R (padPt ℓ x'))) →
        D.lg (τ (Fin.append x c)) = D.lg (τ (Fin.append x' c)) := by
  have hXdpb := isRVPullback_disc1 hXd
  -- step 1: one special bijection `T'` on `𝔭 × KΔ^m`
  have hX'S := tkDef_prodK hXdS m
  have hX'pb := isRVPullback_prodK hXdpb m
  obtain ⟨K₁, Y₁, φ₁, hR₁, g, hg, hgv⟩ := H.defFun hX'S hX'pb hτ
  obtain ⟨K₂, Z₁, ψ₁, hR₂, hc₁⟩ := H.contract (hR₁.tkDef hX'S) (hR₁.isRVPullback hX'pb) hg
  obtain ⟨L', Tp, σp, -, hTp, hTpv⟩ := (hR₁.trans hR₂).flatten
  have hTcontr : ∀ v ∈ D.prodK Xd m, ∀ v' ∈ D.prodK Xd m,
      D.lgv (D.chainFun Tp (padPt L' v)) = D.lgv (D.chainFun Tp (padPt L' v')) →
      D.lg (τ v) = D.lg (τ v') := by
    intro v hv v' hv' hl
    rw [hTpv v hv, hTpv v' hv', lgv_comp_equiv_iff] at hl
    have := hc₁ _ (hR₁.mem hv) _ (hR₁.mem hv') hl
    rwa [hgv v hv, hgv v' hv'] at this
  -- step 2: separation of `R(ran λ)` in `A`
  have hpX := tkDef_padTo hXdS ℓ
  have hpXpb := isRVPullback_padTo hXdpb ℓ
  have hA : D.TKDef S (D.chainFun R '' padTo ℓ Xd) := TKFunV.image' hR.tkFunV_chainFun hpX
  have hApb : D.IsRVPullback (D.chainFun R '' padTo ℓ Xd) := hR.geoValid.isRVPullback_image hpXpb
  have hFV := tkDef_focusSet hXdS hXd hTp
  have hFA : D.TKDef S (D.chainFun R '' padTo ℓ (Xd ∩ {x | x 0 ∈ D.focusSet w Tp})) :=
    TKFunV.image' hR.tkFunV_chainFun (tkDef_padTo (hXdS.inter hFV) ℓ)
  obtain ⟨K₃, Y, φ, hRφ, hsep⟩ := H.sep hA hApb hFA
  refine ⟨K₃, Y, φ, hRφ, fun c hc x hx x' hx' hl => ?_⟩
  -- step 3: `T ∘ R` in the layout of Lemma 3.6
  obtain ⟨L₂, T₂, σ₂, -, hT₂, hT₂v⟩ := hRφ.flatten
  obtain ⟨hRl, hRlv⟩ := valid_liftPad (D := D) hR L₂
  have himage : D.chainFun (R.map (liftComp (Fin.castAdd L₂))) '' padTo L₂ (padTo ℓ Xd) =
      padTo L₂ (D.chainFun R '' padTo ℓ Xd) := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hRlv y hy]
      exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨padPt L₂ y, ⟨y, hy, rfl⟩, hRlv y hy⟩
  have hC : D.Valid S (padTo L₂ (padTo ℓ Xd)) (R.map (liftComp (Fin.castAdd L₂)) ++ T₂) := by
    rw [valid_append, himage]
    exact ⟨hRl, hT₂⟩
  have hcorr : D.Corresp (eSl ℓ L₂) (D.padSet (0 : Fin (ℓ + L₂) → M) w)
      (padTo L₂ (padTo ℓ Xd)) := by
    refine corresp_of_equiv (eSl ℓ L₂) ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      rw [pad_zero_comp]
      exact ⟨_, ⟨fun _ => a, (hXd _).mpr ha, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy1 : y = fun _ : Fin 1 => y 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
      refine ⟨y 0, (hXd y).mp hy, ?_⟩
      have h1 := pad_zero_comp (M := M) (ℓ := ℓ) (L₂ := L₂) (y 0)
      rw [← hy1] at h1
      rw [← h1]
      funext q
      simp
  obtain ⟨hTc, hTcv⟩ := Corresp.valid_liftChain hcorr hC
  set Tc := (R.map (liftComp (Fin.castAdd L₂)) ++ T₂).map (liftComp (eSl ℓ L₂)) with hTcdef
  have hTcval : ∀ a, D.lg a = w → D.chainFun Tc (pad 0 a) ∘ eSl ℓ L₂ =
      φ (D.chainFun R (padPt ℓ (fun _ : Fin 1 => a))) ∘ σ₂ := by
    intro a ha
    have hmem : (fun _ : Fin 1 => a) ∈ Xd := (hXd _).mpr ha
    rw [hTcv _ ⟨a, ha, rfl⟩, pad_zero_comp, chainFun_append, hRlv _ ⟨_, hmem, rfl⟩,
      hT₂v _ ⟨_, ⟨_, hmem, rfl⟩, rfl⟩]
  have hTcl : ∀ a a', D.lg a = w → D.lg a' = w →
      (D.lgv (D.chainFun Tc (pad 0 a)) = D.lgv (D.chainFun Tc (pad 0 a')) ↔
        D.lgv (φ (D.chainFun R (padPt ℓ (fun _ : Fin 1 => a)))) =
          D.lgv (φ (D.chainFun R (padPt ℓ (fun _ : Fin 1 => a'))))) := by
    intro a a' ha ha'
    rw [← lgv_comp_equiv_iff (eSl ℓ L₂), hTcval a ha, hTcval a' ha', lgv_comp_equiv_iff]
  -- membership in `ran λ` depends only on the polydisc of `Tc(𝔭)`
  have hFAiff : ∀ a, D.lg a = w →
      (D.chainFun R (padPt ℓ (fun _ : Fin 1 => a)) ∈
        D.chainFun R '' padTo ℓ (Xd ∩ {x | x 0 ∈ D.focusSet w Tp}) ↔ a ∈ D.focusSet w Tp) := by
    intro a ha
    constructor
    · rintro ⟨_, ⟨x'', ⟨hx''X, hx''F⟩, rfl⟩, he⟩
      have := hR.geoValid.injOn ⟨x'', hx''X, rfl⟩ ⟨_, (hXd _).mpr ha, rfl⟩ he
      have hx'' : x'' = fun _ : Fin 1 => a := by simpa using congrArg (unpad ℓ) this
      rw [hx''] at hx''F
      exact hx''F
    · intro haF
      exact ⟨_, ⟨fun _ => a, ⟨(hXd _).mpr ha, haF⟩, rfl⟩, rfl⟩
  have hsepF : ∀ a ∈ D.disc w, ∀ a' ∈ D.disc w,
      D.lgv (D.chainFun Tc (pad 0 a)) = D.lgv (D.chainFun Tc (pad 0 a')) →
      (a ∈ D.focusSet w Tp ↔ a' ∈ D.focusSet w Tp) := by
    intro a ha a' ha' hl'
    rw [← hFAiff a ha, ← hFAiff a' ha']
    exact hsep _ ⟨_, ⟨_, (hXd (fun _ : Fin 1 => a)).mpr ha, rfl⟩, rfl⟩ _
      ⟨_, ⟨_, (hXd (fun _ : Fin 1 => a')).mpr ha', rfl⟩, rfl⟩ ((hTcl a a' ha ha').mp hl')
  -- step 4: Lemma 3.6 for `Tc` and the slice of `T'` at `c`
  obtain ⟨hRc, hRcv⟩ := valid_slice hXd hTp hc Tp.length
  rw [List.take_length] at hRc hRcv
  have hk₀ : ∀ j, D.lg ((0 : Fin (ℓ + L₂) → M) j) = (0 : Fin (ℓ + L₂) → M) j :=
    fun j => by simp [D.lg_zero]
  have hk₁ : ∀ j, D.lg (Fin.append c (0 : Fin L' → M) j) = Fin.append c (0 : Fin L' → M) j :=
    lg_append_zero hc
  have hyp : ∀ j < (Tp.map (liftComp (eSl m L'))).length,
      D.IsRVPullback (D.chainFun Tc '' D.padSet (0 : Fin (ℓ + L₂) → M) w \
        D.chainFun Tc '' (pad 0 '' D.focusPts (Fin.append c (0 : Fin L' → M)) w
          (Tp.map (liftComp (eSl m L'))) j)) := by
    intro j _
    refine isRVPullback_of_saturated (hTc.geoValid.isRVPullback_image
      (isRVPullback_padSet hk₀ hw)) Set.sdiff_subset ?_
    rintro _ ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, hnot⟩ _ ⟨_, ⟨a'', ha'', rfl⟩, rfl⟩ hl'
    refine ⟨⟨_, ⟨a'', ha'', rfl⟩, rfl⟩, ?_⟩
    rintro ⟨_, ⟨b, hb, rfl⟩, he⟩
    have hbF := focusPts_subset_focusSet hXd hTp hc j hb
    have hba : b = a'' := pad_injective _ (hTc.geoValid.injOn ⟨b, hb.1, rfl⟩ ⟨a'', ha'', rfl⟩ he)
    rw [hba] at hb hbF
    have haa := fiber_singleton H hcont hw hXdS hXd hTp hTc.geoValid hsepF hb.1 hbF a ha hl'.symm
    exact hnot ⟨pad 0 a, ⟨a, haa ▸ hb, rfl⟩, rfl⟩
  have h36 := lemma_3_6 hw hk₀ hk₁ hTc.geoValid hRc.geoValid hyp
  -- the conclusion
  have hx1 : x = fun _ : Fin 1 => x 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  have hx1' : x' = fun _ : Fin 1 => x' 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  have hxa : D.lg (x 0) = w := (hXd x).mp hx
  have hx'a : D.lg (x' 0) = w := (hXd x').mp hx'
  have hl₁ : D.lgv (D.chainFun Tc (pad 0 (x 0))) = D.lgv (D.chainFun Tc (pad 0 (x' 0))) := by
    rw [hTcl _ _ hxa hx'a, ← hx1, ← hx1']
    exact hl
  have h2 := h36 (x 0) hxa (x' 0) hx'a hl₁
  have h3 : D.lgv (D.chainFun Tp (padPt L' (Fin.append x c))) =
      D.lgv (D.chainFun Tp (padPt L' (Fin.append x' c))) := by
    rw [← lgv_comp_equiv_iff (eSl m L')] at h2
    rw [hRcv _ hxa, hRcv _ hx'a, ← hx1, ← hx1'] at h2
    exact h2
  have hmem : ∀ y ∈ Xd, Fin.append y c ∈ D.prodK Xd m := fun y hy =>
    ⟨by simpa using hy, fun j => by simpa using hc j⟩
  exact hTcontr _ (hmem x hx) _ (hmem x' hx') h3

/-- **Theorem 3.8 for `n = 1`.** Let `𝔭 ⊆ VF` be an `S`-definable `RV`-disc (`lg x = w`), `R` a
special bijection on `𝔭`, and `τ : VF × KΔ^m → VF` a function definable over `S`. Then there is a
special bijection `T` on `A = R(𝔭)`, in append form and valid over `S`, such that for every
`c ∈ KΔ^m` the function `τ(-, c) ∘ R⁻¹ ∘ T⁻¹` is `rv`-contractible. `T` does not depend on `c`.

Assumes the cited [Yin I, Corollary 5.6] (`YinCor56`), the cited hypotheses of Section 2 under
which quantifier elimination and Corollary 2.15 are proved (`TConvexQE`, `ResidualStep`,
`ValuationalStep`), and, for statement (*) of Section 2, its cited `TermContinuity`; the base `S` is
closed under `L_TK` with `Γ(S)` nontrivial, and the model is `κ`-saturated with `#S < κ`. -/
theorem theorem_3_8_base (hYin : D.YinCor56) {Tconvex : (convexLanguage L).Theory}
    (hTc : TConvexQE hT Tconvex) (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (hcont : TermContinuity hT) (hS : TKClosed D S) (hSΓ : ∃ s ∈ S, s ≠ 0 ∧ |D.vv s| ≠ 1)
    {κ : Cardinal.{u}} (hsat : letI := D.toLTKStructure; SaturatedExtension.IsSat (L := LTK L) M κ)
    (hSκ : Cardinal.mk S < κ) {w : M} (hw : w ∈ D.KΔ) {𝔭 : Set (Fin 1 → M)}
    (h𝔭S : D.TKDef S 𝔭) (h𝔭 : ∀ x, x ∈ 𝔭 ↔ D.lg (x 0) = w) {ℓ : ℕ} {R : List (SComp M (1 + ℓ))}
    (hR : D.Valid S (padTo ℓ 𝔭) R) {m : ℕ} {τ : (Fin 1 → M) → (Fin m → M) → M}
    (hτ : D.TKFun1 S fun v : Fin (1 + m) → M =>
      τ (fun i => v (Fin.castAdd m i)) (fun j => v (Fin.natAdd 1 j))) :
    ∃ (ℓ' : ℕ) (Tc : List (SComp M (1 + ℓ + ℓ'))), AppendForm Tc ∧
      D.Valid S (padTo ℓ' (D.chainFun R '' padTo ℓ 𝔭)) Tc ∧
      ∀ c : Fin m → M, (∀ j, c j ∈ D.KΔ) → ∀ z ∈ 𝔭, ∀ z' ∈ 𝔭,
        D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z)))) =
          D.lgv (D.chainFun Tc (padPt ℓ' (D.chainFun R (padPt ℓ z')))) →
        D.lg (τ z c) = D.lg (τ z' c) := by
  have H : D.Hyp34 S := ⟨hYin, ⟨Tconvex, hTc⟩, hres, hval, hS, hSΓ, ⟨κ, hsat, hSκ⟩⟩
  obtain ⟨K', Y, φ, hRφ, hcon⟩ := H.base hcont hw h𝔭S h𝔭 hR hτ
  obtain ⟨ℓ', Tc, σ, hAF, hTc', hTcv⟩ := hRφ.flatten
  refine ⟨ℓ', Tc, hAF, hTc', fun c hc z hz z' hz' hl => ?_⟩
  have ha : D.chainFun R (padPt ℓ z) ∈ D.chainFun R '' padTo ℓ 𝔭 := ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have ha' : D.chainFun R (padPt ℓ z') ∈ D.chainFun R '' padTo ℓ 𝔭 := ⟨_, ⟨z', hz', rfl⟩, rfl⟩
  rw [hTcv _ ha, hTcv _ ha', lgv_comp_equiv_iff] at hl
  have hcK : ∀ j, D.lg (c j) = c j := fun j => D.toSignedValuedData.lg_of_mem_KΔ (hc j)
  have := hcon c hcK z hz z' hz' hl
  simpa using this

end TKVFModel

end PseudoExp.Section2
