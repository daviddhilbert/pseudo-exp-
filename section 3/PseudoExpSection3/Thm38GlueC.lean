module

public import PseudoExpSection3.Thm38Split

/-!
# Theorem 3.8: gluing the global scheme over the image of `T_1`

The global scheme `ρ` describes a special bijection `ρ(a)` on the fiber `𝔭'` for every point `a`
of the `rv`-disc of the coordinate `i`. After `T_1`, the point `a` is a function `aU(u)` of the
point `u` of `U = T_1(𝔡)`, and `ρ(aU(u))` is glued over `U` (`Thm38Glue`). This file proves that the
glued chain is a special bijection valid over `S` (`glue_sch_valid`).

The geometric conditions come from the uniformity that `T_1` achieves (`Sch.DataEq.unif`). The local
condition of Definition 3.2 (`locDef_sch`) comes from the options of the scheme: on a polydisc of
the product, one option works at every parameter of the polydisc (`DataEq.e4`), the values of the
`ζ`-subterms of its parameters are constant there (`DataEq.e5`), hence lie in `KΔ` of the polydisc
(`Hyp34.const_mem`), and `aU` agrees there with a function `L_TRV`-definable over `S ∪ KΔ` of the
polydisc (Remark 3.3 (4), `Reach.locL`). So the focus is, on the polydisc, the function defined by
one `L_TRV`-formula with parameters in `S ∪ KΔ` of the polydisc.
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

/-- The value of a term depends only on the values of its variables. -/
theorem lterm_realize_eq_of_vars {β : Type*} [DecidableEq β] :
    ∀ (t : L.Term β) {v v' : β → M}, (∀ b ∈ t.varFinset, v b = v' b) → t.realize v = t.realize v'
  | .var b, _, _, h => h b (by simp [Term.varFinset])
  | .func f ts, v, v', h => by
    show Structure.funMap f (fun i => (ts i).realize v) = Structure.funMap f (fun i => (ts i).realize v')
    congr 1
    funext i
    exact lterm_realize_eq_of_vars (ts i) fun b hb => h b (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hb⟩)

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M}

/-- An `L_T`-term evaluated at functions that are `L_TRV`-definable over `P` (on its variables). -/
theorem cFun1_lterm_of_vars {α β : Type*} [Finite α] [DecidableEq β] {P : Set M} :
    ∀ (t : L.Term β) (val : β → (α → M) → M), (∀ b ∈ t.varFinset, D.CFun1 P (val b)) →
      D.CFun1 P fun u => t.realize fun b => val b u
  | .var b, val, h => (h b (by simp [Term.varFinset])).congr fun u => rfl
  | .func f ts, val, h =>
    (CFun1.funMap f fun i => cFun1_lterm_of_vars (ts i) val fun b hb => h b (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hb⟩)).congr fun u => rfl

theorem mem_zetas_iff {β : Type*} {e t : (LTK L).Term β} :
    t ∈ zetas e ↔ Sum.inr t ∈ (ltPart e).varFinset := by
  simp only [zetas, List.mem_filterMap, Finset.mem_toList]
  constructor
  · rintro ⟨q, hq, ht⟩
    rcases q with q | q
    · simp at ht
    · simp only [Sum.getRight?_inr, Option.some.injEq] at ht
      subst ht
      exact hq
  · intro h
    exact ⟨_, h, rfl⟩

/-- **A `ζ`-value that is constant on a polydisc of the parameter lies in `KΔ` of the polydisc.** -/
theorem zeta_mem_KΔof (H : D.Hyp34 S) {K₂ K₁ : ℕ} {U : Set (Fin K₂ → M)} (hUdef : D.TKDef S U)
    {aU : (Fin K₂ → M) → M} (haU : D.TKFun1 S aU) {u₀ : Fin K₂ → M} (hu₀ : u₀ ∈ U)
    {d : Fin K₁ → M} (hd : ∀ j, D.lg (d j) = d j) {t : (LTK L).Term (S ⊕ (Fin 1 ⊕ Fin K₁))}
    (ht : IsZetaTerm t)
    (hconst : ∀ u ∈ U, D.lgv u = D.lgv u₀ →
      (letI := D.toLTKStructure; t.realize (Sum.elim Subtype.val (Sum.elim (fun _ => aU u) d))) =
      (letI := D.toLTKStructure; t.realize (Sum.elim Subtype.val (Sum.elim (fun _ => aU u₀) d)))) :
    (letI := D.toLTKStructure; t.realize (Sum.elim Subtype.val (Sum.elim (fun _ => aU u₀) d))) ∈
      D.KΔof S (D.lgv (Fin.append u₀ d)) := by
  let _ := D.toLTKStructure
  let Y : Set (Fin (K₂ + K₁) → M) := {v | (fun q => v (Fin.castAdd K₁ q)) ∈ U ∧
    ∀ j, D.lg (v (Fin.natAdd K₂ j)) = v (Fin.natAdd K₂ j)}
  have hY : D.TKDef S Y := by
    have h1 : D.TKDef S {v : Fin (K₂ + K₁) → M | (fun q => v (Fin.castAdd K₁ q)) ∈ U} :=
      (tkFunV_comp_map (Fin.castAdd K₁)).preimage hUdef
    have h2 : D.TKDef S {v : Fin (K₂ + K₁) → M |
        ∀ j, D.lg (v (Fin.natAdd K₂ j)) = v (Fin.natAdd K₂ j)} :=
      (tkDef_iInter fun j => tkDef_eq (tkFun1_var (Fin.natAdd K₂ j)).lg
        (tkFun1_var (Fin.natAdd K₂ j))).congr (by
          ext v; simp only [Set.mem_iInter, Set.mem_ofPred_eq])
    exact h1.inter h2
  let Fv : (Fin (K₂ + K₁) → M) → M := fun v => t.realize (Sum.elim Subtype.val
    (Sum.elim (fun _ => aU (fun q => v (Fin.castAdd K₁ q))) (fun j => v (Fin.natAdd K₂ j))))
  have hF : D.TKFun1 S Fv := by
    have hmap : D.TKFunV S fun v : Fin (K₂ + K₁) → M =>
        (Sum.elim (fun _ : Fin 1 => aU (fun q => v (Fin.castAdd K₁ q)))
          (fun j => v (Fin.natAdd K₂ j)) : Fin 1 ⊕ Fin K₁ → M) :=
      tkFunV_elim (tkFunV_of_coords fun _ => TKFun1.comp_fun (tkFunV_comp_map _) haU)
        (tkFunV_comp_map _)
    exact TKFun1.comp_fun hmap (tkFun1_termS t)
  have hy : Fin.append u₀ d ∈ Y := ⟨by simpa using hu₀, fun j => by simpa using hd j⟩
  have hval : Fv (Fin.append u₀ d) =
      t.realize (Sum.elim Subtype.val (Sum.elim (fun _ => aU u₀) d)) := by
    simp only [Fv, Fin.append_left, Fin.append_right]
  rw [← hval]
  refine H.const_mem hY hF hy (fun y' hy' hl => ?_) ?_
  · have hl₁ : D.lgv (fun q => y' (Fin.castAdd K₁ q)) = D.lgv u₀ := by
      funext q
      have := congrFun hl (Fin.castAdd K₁ q)
      simpa [lgv] using this
    have hl₂ : (fun j => y' (Fin.natAdd K₂ j)) = d := by
      funext j
      have := congrFun hl (Fin.natAdd K₂ j)
      simp only [lgv, Fin.append_right] at this
      rw [← hy'.2 j, this, hd j]
    rw [hval]
    show t.realize (Sum.elim Subtype.val
      (Sum.elim (fun _ => aU (fun q => y' (Fin.castAdd K₁ q))) (fun j => y' (Fin.natAdd K₂ j)))) = _
    rw [hl₂]
    exact hconst _ hy'.1 hl₁
  · rw [hval]
    exact realize_zeta_mem_KΔ _ ht

/-! ### The families of a scheme, read through a function of the second block -/

/-- A family of components over the parameter, read through a function `aU` of the second block. -/
@[expose] def FamComp.toF {K₁ K₂ : ℕ} (f : FamComp M (Fin 1) K₁) (aU : (Fin K₂ → M) → M)
    (h : f.slot ≠ f.coord) : FComp M K₁ K₂ :=
  ⟨f.coord, f.slot, h, fun u => fib f.loc (fun _ => aU u),
    fun u x => f.foc (Sum.elim (fun _ => aU u) x)⟩

namespace Sch

variable {N ℓ m K₂ : ℕ} (ρ : D.Sch S N ℓ)

theorem slot_ne (k : Fin ℓ) : (ρ.comps k).slot ≠ (ρ.comps k).coord := by
  rw [ρ.slot_eq k]; exact (ρ.hne k).symm

/-- The families of the scheme, read through `aU`. -/
@[expose] def fcs (aU : (Fin K₂ → M) → M) : List (FComp M (N + ℓ) K₂) :=
  List.ofFn fun k => (ρ.comps k).toF aU (ρ.slot_ne k)

theorem map_inst_fcs (aU : (Fin K₂ → M) → M) (u : Fin K₂ → M) :
    (ρ.fcs aU).map (·.inst u) = ρ.inst (fun _ => aU u) := by
  simp only [fcs, inst, list, List.map_ofFn]
  rfl

theorem length_fcs (aU : (Fin K₂ → M) → M) : (ρ.fcs aU).length = ℓ := by simp [fcs]

theorem getElem_fcs (aU : (Fin K₂ → M) → M) (k : ℕ) (hk : k < (ρ.fcs aU).length) :
    (ρ.fcs aU)[k] = (ρ.comps ⟨k, by simpa [fcs] using hk⟩).toF aU (ρ.slot_ne _) := by
  simp [fcs]

theorem image_take_eq_stage (P' : Set (Fin N → M)) (a : M) (k : ℕ) :
    D.chainFun ((ρ.inst (fun _ => a)).take k) '' padTo ℓ P' = ρ.stage P' k a := by
  rw [stage, fib_img]

theorem unif_stage {P' : Set (Fin N → M)} {τ' : M → (Fin N → M) → (Fin m → M) → M} {w0 : M}
    {U : Set (Fin K₂ → M)} {aU : (Fin K₂ → M) → M}
    (hW : ∀ u ∈ U, ρ.W P' τ' w0 (fun _ => aU u))
    (hE : ∀ u ∈ U, ∀ u' ∈ U, D.lgv u = D.lgv u' → ρ.DataEq P' τ' (aU u) (aU u'))
    (k : Fin ℓ) :
    D.Unif U (fun u => ρ.stage P' k (aU u)) (fun u => fib (ρ.comps k).loc (fun _ => aU u)) := by
  intro u hu u' hu' hl
  have h1 := (hE u hu u' hu' hl).unif (hW u' hu') k
  have h2 := (hE u' hu' u hu hl.symm).unif (hW u hu) k
  exact ⟨h1.1, h1.2.1, fun x x' hx hx' hxx =>
    ⟨h1.2.2 x x' hx hx' hxx, h2.2.2 x' x hx' hx hxx.symm⟩⟩

end Sch

/-! ### Chains, stage by stage -/

theorem unifChain_of_forall {K₁ K₂ : ℕ} {Y : Set (Fin K₂ → M)} :
    ∀ (fcs : List (FComp M K₁ K₂)) (Xf : (Fin K₂ → M) → Set (Fin K₁ → M)),
      (∀ (k : ℕ) (hk : k < fcs.length),
        D.Unif Y (fun y => D.chainFun ((fcs.map (·.inst y)).take k) '' Xf y) (fcs[k]).locus) →
      D.UnifChain Y Xf fcs
  | [], _, _ => trivial
  | fc :: fcs, Xf, h => by
    refine ⟨?_, unifChain_of_forall fcs _ fun k hk => ?_⟩
    · have := h 0 (by simp)
      simpa using this
    · have := h (k + 1) (by simpa using hk)
      simpa [List.take_succ_cons, image_chainFun_cons] using this

theorem locDefChain_of_forall {K₁ K₂ K : ℕ} (dc : Decomp K₁ K₂ K) {Y : Set (Fin K₂ → M)} :
    ∀ (fcs : List (FComp M K₁ K₂)) (Xf : (Fin K₂ → M) → Set (Fin K₁ → M)),
      (∀ (k : ℕ) (hk : k < fcs.length),
        D.LocDef S (prodSet dc Y (fun y => D.chainFun ((fcs.map (·.inst y)).take k) '' Xf y))
          ((fcs[k]).glue dc Y)) →
      D.LocDefChain S dc Y Xf fcs
  | [], _, _ => trivial
  | fc :: fcs, Xf, h => by
    refine ⟨?_, locDefChain_of_forall dc fcs _ fun k hk => ?_⟩
    · have := h 0 (by simp)
      simpa using this
    · have := h (k + 1) (by simpa using hk)
      simpa [List.take_succ_cons, image_chainFun_cons] using this

/-! ### The local condition -/

/-- **The local condition of Definition 3.2 for a glued component of the scheme.** -/
theorem locDef_sch (H : D.Hyp34 S) {N ℓ m K₂ K : ℕ} (dc : Decomp (N + ℓ) K₂ K)
    {U : Set (Fin K₂ → M)} (hUpb : D.IsRVPullback U) (hUdef : D.TKDef S U)
    {aU : (Fin K₂ → M) → M} (haU : D.LocL S U aU) (ρ : D.Sch S N ℓ) {P' : Set (Fin N → M)}
    {τ' : M → (Fin N → M) → (Fin m → M) → M} {w0 : M}
    (hW : ∀ u ∈ U, ρ.W P' τ' w0 (fun _ => aU u))
    (hE : ∀ u ∈ U, ∀ u' ∈ U, D.lgv u = D.lgv u' → ρ.DataEq P' τ' (aU u) (aU u'))
    (k : Fin ℓ) :
    D.LocDef S (prodSet dc U (fun u => ρ.stage P' k (aU u)))
      (((ρ.comps k).toF aU (ρ.slot_ne k)).glue dc U) := by
  have hUk := ρ.unif_stage hW hE k
  intro z hz hzH
  obtain ⟨z₀, hz₀, hl, hfr⟩ := hzH
  have hzp : z ∈ D.hullPolydisc (prodSet dc U (fun u => ρ.stage P' k (aU u))) z₀ := ⟨hl, hfr⟩
  have hcongr := hullPolydisc_congr (D := D.toSignedValuedData)
    (prodSet dc U (fun u => ρ.stage P' k (aU u))) hl
  have hu₀ : z₀ ∘ dc.e₂ ∈ U := hz₀.1
  have hx₀ : z₀ ∘ dc.e₁ ∈ ρ.stage P' k (aU (z₀ ∘ dc.e₂)) := hz₀.2
  -- the polydisc of the product through `z`
  have hmem : ∀ y, y ∈ D.hullPolydisc (prodSet dc U (fun u => ρ.stage P' k (aU u))) z ↔
      y ∘ dc.e₂ ∈ D.hullPolydisc U (z₀ ∘ dc.e₂) ∧
        y ∘ dc.e₁ ∈ D.hullPolydisc (ρ.stage P' k (aU (z₀ ∘ dc.e₂))) (z₀ ∘ dc.e₁) := by
    intro y
    rw [hcongr]
    exact mem_hullPolydisc_prodSet dc hUk hz₀ y
  obtain ⟨hz₂, hz₁⟩ := (mem_hullPolydisc_prodSet dc hUk hz₀ z).mp hzp
  have hd : D.lgv (z ∘ dc.e₁) = D.lgv (z₀ ∘ dc.e₁) := hz₁.1
  have hdK : ∀ j, D.lg (D.lgv (z ∘ dc.e₁) j) = D.lgv (z ∘ dc.e₁) j := fun j => D.lg_lg _
  have hHU : ∀ u ∈ D.hullPolydisc U (z₀ ∘ dc.e₂), u ∈ U ∧ D.lgv u = D.lgv (z₀ ∘ dc.e₂) :=
    fun u hu => ⟨hUpb.hullPolydisc_subset hu₀ hu, hu.1⟩
  have hEu : ∀ u ∈ D.hullPolydisc U (z₀ ∘ dc.e₂),
      ρ.DataEq P' τ' (aU (z₀ ∘ dc.e₂)) (aU u) :=
    fun u hu => hE _ hu₀ u (hHU u hu).1 (hHU u hu).2.symm
  have hz₂U : z ∘ dc.e₂ ∈ U := (hHU _ hz₂).1
  have hzH₀ : z ∘ dc.e₁ ∈ D.rvHull (ρ.stage P' k (aU (z₀ ∘ dc.e₂))) := hullPolydisc_subset hx₀ hz₁
  have hzH' : z ∘ dc.e₁ ∈ D.rvHull (ρ.stage P' k (aU (z ∘ dc.e₂))) :=
    hUk.mem_rvHull hz₂U hu₀ hz₂.1 hx₀ hz₁
  have hzL : z ∘ dc.e₁ ∈ fib (ρ.comps k).loc (fun _ => aU (z₀ ∘ dc.e₂)) :=
    ((hUk _ hz₂U _ hu₀ hz₂.1).2.2 _ _ hzH' hzH₀ rfl).mp hz
  -- the option at `z`
  obtain ⟨-, -, hcov, -⟩ := hW _ hu₀
  obtain ⟨o, ho, hoW⟩ := hcov k (z ∘ dc.e₁) hzL hzH₀
  -- it works at every parameter of the polydisc
  have hwork : ∀ u ∈ D.hullPolydisc U (z₀ ∘ dc.e₂), ∃ x,
      x ∈ D.rvHull (ρ.stage P' k (aU u)) ∧ D.lgv x = D.lgv (z ∘ dc.e₁) ∧
      D.OptWorks o (aU u) (ρ.stage P' k (aU u)) ((ρ.comps k).at' (fun _ => aU u)) x :=
    fun u hu => ((hEu u hu).e4 k o ho _ hdK).mp ⟨z ∘ dc.e₁, hzH₀, rfl, hoW⟩
  have htr : ∀ u ∈ D.hullPolydisc U (z₀ ∘ dc.e₂), ∀ x, D.lgv x = D.lgv (z ∘ dc.e₁) → ∀ y,
      y ∈ D.hullPolydisc (ρ.stage P' k (aU (z₀ ∘ dc.e₂))) (z₀ ∘ dc.e₁) →
      y ∈ D.hullPolydisc (ρ.stage P' k (aU u)) x := by
    intro u hu x hx y hy
    have hfr' : D.frozen (ρ.stage P' k (aU u)) (D.lgv (z ∘ dc.e₁)) =
        D.frozen (ρ.stage P' k (aU (z₀ ∘ dc.e₂))) (D.lgv (z ∘ dc.e₁)) :=
      Set.ext fun j => ((hEu u hu).e2 k j _ hdK).symm
    show y ∈ D.rvPolydisc (D.lgv x) (D.frozen _ (D.lgv x))
    rw [hx, hfr', hd]
    exact hy
  -- the function given by the option
  let Φ : (Fin K → M) → M := fun y =>
    if h : ∃! v, Fin.snoc (y ∘ dc.e₁) v ∈ o.set D (aU (y ∘ dc.e₂)) (D.lgv (z ∘ dc.e₁)) then
      h.exists.choose else 0
  have hΦ : ∀ y ∈ D.hullPolydisc (prodSet dc U (fun u => ρ.stage P' k (aU u))) z,
      Fin.snoc (y ∘ dc.e₁) (Φ y) ∈ o.set D (aU (y ∘ dc.e₂)) (D.lgv (z ∘ dc.e₁)) ∧
      ∀ v, Fin.snoc (y ∘ dc.e₁) v ∈ o.set D (aU (y ∘ dc.e₂)) (D.lgv (z ∘ dc.e₁)) → v = Φ y := by
    intro y hy
    obtain ⟨hy₂, hy₁⟩ := (hmem y).mp hy
    obtain ⟨x, -, hx, hxW⟩ := hwork _ hy₂
    have hy₁' := htr _ hy₂ x hx _ hy₁
    have hex : ∃! v, Fin.snoc (y ∘ dc.e₁) v ∈ o.set D (aU (y ∘ dc.e₂)) (D.lgv (z ∘ dc.e₁)) := by
      obtain ⟨v, hv⟩ := hxW.1 _ hy₁'
      rw [hx] at hv
      refine ⟨v, hv, fun v' hv' => hxW.2.1 _ hy₁' v' v (by rw [hx]; exact hv') (by rw [hx]; exact hv)⟩
    have hΦy : Φ y = hex.exists.choose := by simp only [Φ, hex, ↓reduceDIte]
    exact ⟨hΦy ▸ hex.exists.choose_spec, fun v hv => hΦy ▸ hex.unique hv hex.exists.choose_spec⟩
  -- the parameters, with the `ζ`-values frozen at `z₀`
  obtain ⟨μa, hμa, hμa_eq⟩ := haU.2 _ hu₀
  have hlz₂ : ∀ i, D.lgv (z₀ ∘ dc.e₂) i = D.lgv z (dc.e₂ i) := fun i => (congrFun hz₂.1 i).symm
  have hPd : ∀ i, D.lgv (z ∘ dc.e₁) i ∈ S ∪ D.KΔof S (D.lgv z) :=
    fun i => Or.inr (mem_KΔof (D.lgv_mem_KΔ z) (dc.e₁ i))
  have hPu₀ : ∀ i, D.lgv (z₀ ∘ dc.e₂) i ∈ S ∪ D.KΔof S (D.lgv z) :=
    fun i => Or.inr (by rw [hlz₂]; exact mem_KΔof (D.lgv_mem_KΔ z) _)
  have hPx₀ : ∀ i, D.lgv (z₀ ∘ dc.e₁) i ∈ S ∪ D.KΔof S (D.lgv z) := fun i => by
    rw [← hd]; exact hPd i
  have hμaP : D.CFun1 (S ∪ D.KΔof S (D.lgv z)) μa :=
    CDefOn.mono hμa (Set.union_subset_union_right S (KΔof_mono fun i => Or.inr ⟨dc.e₂ i, hlz₂ i⟩))
  let g₀ : (LTK L).Term (S ⊕ (Fin 1 ⊕ Fin (N + ℓ))) → M := fun t =>
    (letI := D.toLTKStructure;
      t.realize (Sum.elim Subtype.val (Sum.elim (fun _ => aU (z₀ ∘ dc.e₂)) (D.lgv (z ∘ dc.e₁)))))
  have hg₀ : ∀ j, ∀ t ∈ zetas (o.e j), g₀ t ∈ S ∪ D.KΔof S (D.lgv z) := by
    intro j t ht
    refine Or.inr (KΔof_mono ?_ (zeta_mem_KΔof H hUdef haU.1 hu₀ hdK
      (isZetaTerm_of_mem_zetas ht) fun u hu hlu => ?_))
    · intro q
      refine Or.inr ?_
      induction q using Fin.addCases with
      | left q => exact ⟨dc.e₂ q, by simpa [lgv] using hlz₂ q⟩
      | right q => exact ⟨dc.e₁ q, by simp [lgv, D.lg_lg]⟩
    · exact ((hE _ hu₀ u hu hlu.symm).e5 k o ho j t ht _ hdK).symm
  let par' : M → Fin o.r → M := fun b j =>
    (ltPart (o.e j)).realize (Sum.elim (Sum.elim Subtype.val
      (Sum.elim (fun _ => b) (D.lgv (z ∘ dc.e₁)))) g₀)
  have hpar : ∀ u ∈ D.hullPolydisc U (z₀ ∘ dc.e₂),
      par' (μa u) = o.par D (aU u) (D.lgv (z ∘ dc.e₁)) := by
    intro u hu
    funext j
    have hμ : μa u = aU u := hμa_eq u (hHU u hu).1 (hHU u hu).2
    let _ := D.toLTKStructure
    have h1 := realize_ltPart (D := D)
      (Sum.elim Subtype.val (Sum.elim (fun _ => aU u) (D.lgv (z ∘ dc.e₁))))
      (fun t => t.realize (Sum.elim Subtype.val (Sum.elim (fun _ => aU u) (D.lgv (z ∘ dc.e₁)))))
      (fun _ _ => rfl) (o.e j)
    show _ = (o.e j).realize _
    rw [h1]
    refine lterm_realize_eq_of_vars (ltPart (o.e j)) fun q hq => ?_
    rcases q with b | t
    · simp only [Sum.elim_inl]
      rw [hμ]
    · simp only [Sum.elim_inr]
      exact (hEu u hu).e5 k o ho j t (mem_zetas_iff.mpr (by convert hq)) _ hdK
  have hparC : ∀ j, D.CFun1 (S ∪ D.KΔof S (D.lgv z))
      (fun w : Fin (K + 1) → M => par' (μa (w ∘ (Fin.castSucc ∘ dc.e₂))) j) := by
    intro j
    refine cFun1_lterm_of_vars (ltPart (o.e j)) (fun q w => Sum.elim (Sum.elim Subtype.val
      (Sum.elim (fun _ => μa (w ∘ (Fin.castSucc ∘ dc.e₂))) (D.lgv (z ∘ dc.e₁)))) g₀ q) ?_
    intro q hq
    rcases q with (s | (i | i)) | t
    · exact cFun1_const (Or.inl s.2)
    · exact hμaP.comp_vec fun q => cFun1_var _
    · exact cFun1_const (hPd i)
    · exact cFun1_const (hg₀ j t (mem_zetas_iff.mpr (by convert hq)))
  let Ψ : (Fin (K + 1) → M) → (Fin o.r ⊕ Fin (N + ℓ + 1) → M) := fun w =>
    Sum.elim (par' (μa (w ∘ (Fin.castSucc ∘ dc.e₂))))
      (Fin.snoc (w ∘ (Fin.castSucc ∘ dc.e₁)) (w (Fin.last K)))
  have hΨ : D.CFunV (S ∪ D.KΔof S (D.lgv z)) Ψ := by
    refine cFunV_of_coords fun q => ?_
    rcases q with j | q
    · exact hparC j
    · refine Fin.lastCases ?_ (fun i => ?_) q
      · exact (cFun1_var (Fin.last K)).congr fun w => by simp [Ψ]
      · exact (cFun1_var (Fin.castSucc (dc.e₁ i))).congr fun w => by simp [Ψ]
  have hχ : D.CDefOn (S ∪ D.KΔof S (D.lgv z)) {v : Fin o.r ⊕ Fin (N + ℓ + 1) → M |
      (letI := convexStructure D.valuationSubring L; o.χ.Realize v)} := by
    have h : D.CDefOn ∅ {v : Fin o.r ⊕ Fin (N + ℓ + 1) → M |
        (letI := convexStructure D.valuationSubring L; o.χ.Realize v)} := by
      let _ := convexStructure D.valuationSubring L
      exact (Set.empty_definable_iff).mpr ⟨o.χ, rfl⟩
    exact h.mono (Set.empty_subset _)
  refine ⟨Φ, fun y hy => ?_, fun y hy => ?_, fun y hy y' hy' hyy => ?_, ?_⟩
  · -- the function agrees with the focus
    obtain ⟨hyH, hyX⟩ := hy
    obtain ⟨hy₂, hy₁⟩ := (hmem y).mp hyH
    obtain ⟨x, -, hx, hxW⟩ := hwork _ hy₂
    have hy₁' := htr _ hy₂ x hx _ hy₁
    show Φ y = (if y ∘ dc.e₂ ∈ U then (ρ.comps k).foc (Sum.elim (fun _ => aU (y ∘ dc.e₂))
      (y ∘ dc.e₁)) else 0)
    simp only [hyX.1, ↓reduceIte]
    exact hxW.2.2.1 _ hy₁' hyX.2 (Φ y) (by rw [hx]; exact (hΦ y hyH).1)
  · -- it lies in the `rv`-fiber of the targeted coordinate
    obtain ⟨hy₂, hy₁⟩ := (hmem y).mp hy
    obtain ⟨x, -, hx, hxW⟩ := hwork _ hy₂
    exact hxW.2.2.2.1 _ (htr _ hy₂ x hx _ hy₁) (Φ y) (by rw [hx]; exact (hΦ y hy).1)
  · -- it depends only on the other coordinates
    have h₂ : y ∘ dc.e₂ = y' ∘ dc.e₂ := funext fun j => hyy _ (fun h => dc.disj _ _ h.symm)
    obtain ⟨hy₂, hy₁⟩ := (hmem y).mp hy
    obtain ⟨-, hy'₁⟩ := (hmem y').mp hy'
    obtain ⟨x, -, hx, hxW⟩ := hwork _ hy₂
    have h1 := htr _ hy₂ x hx _ hy₁
    have h1' := htr _ hy₂ x hx _ hy'₁
    have hm' := (hΦ y' hy').1
    rw [← h₂] at hm'
    exact hxW.2.2.2.2 _ h1 _ h1' (fun j hj => hyy (dc.e₁ j) (fun h => hj (dc.inj₁ h))) (Φ y)
      (Φ y') (by rw [hx]; exact (hΦ y hy).1) (by rw [hx]; exact hm')
  · -- the graph is `L_TRV`-definable over `S ∪ KΔ` of the polydisc
    have hG1 := cDefOn_hullPolydisc (A := U) hPu₀ (Fin.castSucc ∘ dc.e₂ : Fin K₂ → Fin (K + 1))
    have hG2 := cDefOn_hullPolydisc (A := ρ.stage P' k (aU (z₀ ∘ dc.e₂))) hPx₀
      (Fin.castSucc ∘ dc.e₁ : Fin (N + ℓ) → Fin (K + 1))
    refine ((hG1.inter hG2).inter (CFunV.preimage' hΨ hχ)).congr ?_
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    have hi₂ : Fin.init w ∘ dc.e₂ = w ∘ (Fin.castSucc ∘ dc.e₂) := rfl
    have hi₁ : Fin.init w ∘ dc.e₁ = w ∘ (Fin.castSucc ∘ dc.e₁) := rfl
    rw [hmem (Fin.init w), hi₂, hi₁]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hy : Fin.init w ∈ D.hullPolydisc (prodSet dc U (fun u => ρ.stage P' k (aU u))) z :=
        (hmem _).mpr ⟨h1, h2⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have hset : Fin.snoc (Fin.init w ∘ dc.e₁) (w (Fin.last K)) ∈
          o.set D (aU (Fin.init w ∘ dc.e₂)) (D.lgv (z ∘ dc.e₁)) := by
        have e := hpar (Fin.init w ∘ dc.e₂) h1
        simp only [Opt.set, Set.mem_ofPred_eq]
        rw [← e]
        exact h3
      exact (hΦ _ hy).2 _ hset
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hy : Fin.init w ∈ D.hullPolydisc (prodSet dc U (fun u => ρ.stage P' k (aU u))) z :=
        (hmem _).mpr ⟨h1, h2⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have hset := (hΦ _ hy).1
      rw [← h3] at hset
      have e := hpar (Fin.init w ∘ dc.e₂) h1
      simp only [Opt.set, Set.mem_ofPred_eq] at hset
      rw [← e] at hset
      exact hset

/-! ### The glued scheme -/

/-- **The global scheme, glued over `U`, is a special bijection valid over `S`.** -/
theorem glue_sch_valid (H : D.Hyp34 S) {N ℓ m K₂ K : ℕ} (dc : Decomp (N + ℓ) K₂ K)
    {U : Set (Fin K₂ → M)} (hUpb : D.IsRVPullback U) (hUdef : D.TKDef S U)
    {aU : (Fin K₂ → M) → M} (haU : D.LocL S U aU) (ρ : D.Sch S N ℓ) {P' : Set (Fin N → M)}
    {τ' : M → (Fin N → M) → (Fin m → M) → M} {w0 : M}
    (hW : ∀ u ∈ U, ρ.W P' τ' w0 (fun _ => aU u))
    (hE : ∀ u ∈ U, ∀ u' ∈ U, D.lgv u = D.lgv u' → ρ.DataEq P' τ' (aU u) (aU u')) :
    D.Valid S (prodSet dc U (fun _ => padTo ℓ P')) ((ρ.fcs aU).map (·.glue dc U)) ∧
    D.chainFun ((ρ.fcs aU).map (·.glue dc U)) '' prodSet dc U (fun _ => padTo ℓ P') =
      prodSet dc U (fun u => D.chainFun (ρ.inst (fun _ => aU u)) '' padTo ℓ P') ∧
    ∀ z ∈ prodSet dc U (fun _ => padTo ℓ P'),
      D.chainFun ((ρ.fcs aU).map (·.glue dc U)) z ∘ dc.e₁ =
          D.chainFun (ρ.inst (fun _ => aU (z ∘ dc.e₂))) (z ∘ dc.e₁) ∧
        D.chainFun ((ρ.fcs aU).map (·.glue dc U)) z ∘ dc.e₂ = z ∘ dc.e₂ := by
  have hfib : ∀ u ∈ U, D.GeoValid ((fun _ => padTo ℓ P') u) ((ρ.fcs aU).map (·.inst u)) := by
    intro u hu
    rw [ρ.map_inst_fcs]
    have h := (hW u hu).2.1
    rw [famGeoValid_iff, Sch.fib_fam0] at h
    exact h
  have hstage : ∀ (k : ℕ) (u : Fin K₂ → M),
      D.chainFun (((ρ.fcs aU).map (·.inst u)).take k) '' padTo ℓ P' = ρ.stage P' k (aU u) := by
    intro k u
    rw [ρ.map_inst_fcs, ρ.image_take_eq_stage]
  have hU : D.UnifChain U (fun _ => padTo ℓ P') (ρ.fcs aU) := by
    refine unifChain_of_forall _ _ fun k hk => ?_
    have hk' : k < ℓ := by rwa [ρ.length_fcs] at hk
    have e : (fun u => D.chainFun (((ρ.fcs aU).map (·.inst u)).take k) '' padTo ℓ P') =
        fun u => ρ.stage P' (⟨k, hk'⟩ : Fin ℓ) (aU u) := funext fun u => hstage k u
    rw [e, ρ.getElem_fcs aU k hk]
    exact ρ.unif_stage hW hE ⟨k, hk'⟩
  have hdef : ∀ fc ∈ ρ.fcs aU,
      D.TKDef S {v : Fin (N + ℓ) ⊕ Fin K₂ → M | v ∘ Sum.inl ∈ fc.locus (v ∘ Sum.inr)} ∧
      D.TKFun1 S fun v : Fin (N + ℓ) ⊕ Fin K₂ → M => fc.focus (v ∘ Sum.inr) (v ∘ Sum.inl) := by
    intro fc hfc
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hfc
    have hmap : D.TKFunV S fun v : Fin (N + ℓ) ⊕ Fin K₂ → M =>
        (Sum.elim (fun _ : Fin 1 => aU (v ∘ Sum.inr)) (v ∘ Sum.inl) : Fin 1 ⊕ Fin (N + ℓ) → M) :=
      tkFunV_elim (tkFunV_of_coords fun _ => TKFun1.comp_fun (tkFunV_comp_map _) haU.1)
        (tkFunV_comp_map _)
    exact ⟨(hmap.preimage (ρ.loc_def k)).congr rfl, TKFun1.comp_fun hmap (ρ.foc_def k)⟩
  have hloc : D.LocDefChain S dc U (fun _ => padTo ℓ P') (ρ.fcs aU) := by
    refine locDefChain_of_forall dc _ _ fun k hk => ?_
    have hk' : k < ℓ := by rwa [ρ.length_fcs] at hk
    have e : (fun u => D.chainFun (((ρ.fcs aU).map (·.inst u)).take k) '' padTo ℓ P') =
        fun u => ρ.stage P' (⟨k, hk'⟩ : Fin ℓ) (aU u) := funext fun u => hstage k u
    rw [e, ρ.getElem_fcs aU k hk]
    exact locDef_sch H dc hUpb hUdef haU ρ hW hE ⟨k, hk'⟩
  refine ⟨glue_valid dc hUpb hUdef _ _ hfib hU hdef hloc, ?_, fun z hz => ?_⟩
  · rw [image_glue_chain]
    congr 1
    funext u
    rw [ρ.map_inst_fcs]
  · obtain ⟨h₁, h₂⟩ := (glue_geoValid dc hUpb _ _ hfib hU).2 z hz
    rw [ρ.map_inst_fcs] at h₁
    exact ⟨h₁, h₂⟩

end TKVFModel

end PseudoExp.Section2
