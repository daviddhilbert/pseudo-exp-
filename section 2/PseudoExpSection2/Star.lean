module

public import PseudoExpSection2.StarRelations

/-!
# The construction (★) of the quantifier-elimination proof

The first two stages of the proof of Theorem 2.5. Let `N`, `V` be models of `TKVF`, with data
`DN`, `DV`. Let `ρ : N → V` map `K(N)` into `K(V)` and be partial elementary on `K(N)` in `L_T`
(`KElem`). Start from a relation `G ⊆ N × V` with the invariants `Good` below, for instance the
graph of an embedding `σ` of a substructure that agrees with `ρ` on `K`.

Then `G` extends to a relation `R` with the same invariants whose domain contains `K(N)` and
`π(K(N))` (`star_construction`). By `domEmb`, `R` is the graph of an `L_T`-embedding `f` of an `L_T`-substructure
that preserves the valuation ring, agrees with `ρ` on `K(N)` and satisfies `f(π c) = π(ρ c)`.

The invariants (`Good ρ R`):
* `R` is partial elementary in `L_T`, with domain `D` closed under the function symbols;
* `R` preserves and reflects the valuation ring;
* `R` agrees with `ρ` on `K ∩ D`, and with `π ∘ ρ` along `π` on `K⁺`;
* every unit of `D` is infinitesimally close to an element of `K ∩ D` (the residues of `D` come
  from `K ∩ D`);
* `π(|vv y|) ∈ D` for every `y ∈ D \ {0}` (the values of `D` are lifted by `π` into `D`).

The proof is Zorn's lemma. The union of a chain keeps the invariants (`Good.sUnion`). A maximal
relation contains `K(N)` in its domain, by the cited residual step (`Good.residual`), and
`π(K(N)⁺)`, by the cited valuational step (`Good.valuational`). Both steps are from the proof of
quantifier elimination for `T_convex` (van den Dries–Lewenberg 1995, Theorem 3.10) and the
Wilkie inequality (van den Dries 1997, §5); see `StarPrelim`.

In the paper, the two stages alternate: first `Γ(𝕊)` is enlarged to a `T_exp`-model inside `Γ`
with `K` fixed, then `K(𝕊)` is enlarged. Here `ρ` is fixed in advance on all of `K(N)`, which
covers both stages at once: the residual step adds an element of `K`, the valuational step adds
`π` of an element of `K`.
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}

/-! ### Facts in one model -/

namespace TKVFModel

variable {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
  [TopologicalSpace M] [OrderTopology M] [L.Structure M] (D : TKVFModel hT hexp M)

theorem abs_mem_K {a : M} (ha : a ∈ D.K) : |a| ∈ D.K := by
  rcases abs_choice a with h | h <;> rw [h]
  · exact ha
  · exact D.K.neg_mem ha

theorem abs_vv_mem_K {x : M} (hx : x ≠ 0) : |D.vv x| ∈ D.K := D.abs_mem_K (D.vv_mem x hx)

theorem abs_vv_pos {x : M} (hx : x ≠ 0) : 0 < |D.vv x| := abs_pos.mpr (D.vv_ne_zero x hx)

theorem close_trans {a b c : M} (h₁ : |D.vv (a - b)| < 1) (h₂ : |D.vv (b - c)| < 1) :
    |D.vv (a - c)| < 1 := by
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]
  exact (D.abs_vv_add_le _ _).trans_lt (max_lt h₁ h₂)

theorem close_symm {a b : M} (h : |D.vv (a - b)| < 1) : |D.vv (b - a)| < 1 := by
  rwa [← neg_sub, D.vv_neg, abs_neg]

theorem unit_of_close {k w : M} (hk : |D.vv k| = 1) (h : |D.vv (k - w)| < 1) :
    |D.vv w| = 1 := by
  have h' : |D.vv (-(k - w))| < |D.vv k| := by rwa [D.vv_neg, abs_neg, hk]
  have := D.vv_add_eq_of_lt h'
  rw [show -(k - w) + k = w by ring] at this
  rw [this, hk]

theorem eq_of_close_K {a b : M} (ha : a ∈ D.K) (hb : b ∈ D.K) (h : |D.vv (a - b)| < 1) :
    a = b :=
  sub_eq_zero.mp (D.eq_zero_of_mem_of_abs_vv_lt (D.K.sub_mem ha hb) h)

theorem vv_pw_π (g : NamedFieldPowers M hT.graph) (e : E) {c : M} (hc : c ∈ D.K) (hc0 : 0 < c) :
    D.vv (pw g e (D.π c)) = pw g e c := by
  rw [← D.π_pw g e hc hc0]
  exact D.vv_π _ (D.pw_mem_K g e hc) (pw_pos g e hc0).ne'

theorem abs_vv_π {c : M} (hc : c ∈ D.K) (hc0 : 0 < c) : |D.vv (D.π c)| = c := by
  rw [D.vv_π c hc hc0.ne', abs_of_pos hc0]

end TKVFModel

/-! ### The invariants -/

section Star

variable {N V : Type u} [Field N] [LinearOrder N] [IsStrictOrderedRing N] [TopologicalSpace N]
  [OrderTopology N] [L.Structure N] [Field V] [LinearOrder V] [IsStrictOrderedRing V]
  [TopologicalSpace V] [OrderTopology V] [L.Structure V]
  (DN : TKVFModel hT hexp N) (DV : TKVFModel hT hexp V)

/-- The graph of `ρ` on `K(N)`. -/
@[expose] def graphK (ρ : N → V) : Set (N × V) := {p | p.1 ∈ DN.K ∧ p.2 = ρ p.1}

/-- `ρ` maps `K(N)` into `K(V)` and is partial elementary on `K(N)` in `L_T`. -/
structure KElem (ρ : N → V) : Prop where
  mem_K : ∀ c ∈ DN.K, ρ c ∈ DV.K
  pe : PE2 (L := L) (graphK DN ρ)

/-- The invariants of the construction (★). -/
structure Good (ρ : N → V) (R : Set (N × V)) : Prop where
  closed2 : Closed2 (L := L) R
  O : ∀ p ∈ R, |DV.vv p.2| ≤ 1 ↔ |DN.vv p.1| ≤ 1
  K : ∀ c ∈ Dom R, c ∈ DN.K → (c, ρ c) ∈ R
  π : ∀ c ∈ DN.K, 0 < c → DN.π c ∈ Dom R → (DN.π c, DV.π (ρ c)) ∈ R
  res : ∀ y ∈ Dom R, |DN.vv y| = 1 → ∃ k ∈ Dom R, k ∈ DN.K ∧ |DN.vv (y - k)| < 1
  val : ∀ y ∈ Dom R, y ≠ 0 → DN.π |DN.vv y| ∈ Dom R

variable {DN DV} {ρ : N → V}

omit [Field V] [LinearOrder V] [IsStrictOrderedRing V] [TopologicalSpace V] [OrderTopology V]
  [L.Structure V] in
theorem mem_graphK {c : N} (hc : c ∈ DN.K) : (c, ρ c) ∈ graphK DN ρ := ⟨hc, rfl⟩

omit [Field V] [LinearOrder V] [IsStrictOrderedRing V] [TopologicalSpace V] [OrderTopology V]
  [L.Structure V] in
theorem Dom_graphK : Dom (graphK DN ρ) = DN.K := by
  ext x
  exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨ρ x, h, rfl⟩⟩

namespace KElem

variable (hρ : KElem DN DV ρ)
include hρ

theorem closed2 : Closed2 (L := L) (graphK DN ρ) :=
  ⟨hρ.pe, fun f x hx => by rw [Dom_graphK] at hx ⊢; exact DN.K_closed f x hx⟩

theorem pos_iff {c : N} (hc : c ∈ DN.K) : 0 < ρ c ↔ 0 < c :=
  hρ.closed2.pos_iff DN.interprets_terms DV.interprets_terms (mem_graphK hc)

theorem lt_iff {a b : N} (ha : a ∈ DN.K) (hb : b ∈ DN.K) : ρ a < ρ b ↔ a < b :=
  hρ.closed2.lt_iff DN.interprets_terms DV.interprets_terms (mem_graphK ha) (mem_graphK hb)

theorem map_one : ρ 1 = 1 :=
  (hρ.closed2.one_mem DN.interprets_terms DV.interprets_terms).2.symm

theorem map_mul {a b : N} (ha : a ∈ DN.K) (hb : b ∈ DN.K) : ρ (a * b) = ρ a * ρ b :=
  (hρ.closed2.mul_mem DN.interprets_terms DV.interprets_terms (mem_graphK ha)
    (mem_graphK hb)).2.symm

theorem map_pw (gN : NamedFieldPowers N hT.graph) (gV : NamedFieldPowers V hT.graph) (e : E)
    {c : N} (hc : c ∈ DN.K) : ρ (pw gN e c) = pw gV e (ρ c) := by
  have : N ⊨ T := DN.models_T
  exact (hρ.closed2.pw_mem hT gN gV e (mem_graphK hc)).2.symm

theorem map_funMap {n : ℕ} (f : L.Functions n) (xs : Fin n → N) (hxs : ∀ i, xs i ∈ DN.K) :
    ρ (funMap f xs) = funMap f (ρ ∘ xs) :=
  (hρ.closed2.funMap_mem f xs (ρ ∘ xs) (fun i => mem_graphK (hxs i))).2.symm

end KElem

namespace Good

variable {R : Set (N × V)} (hR : Good DN DV ρ R)
include hR

theorem zero_mem : ((0 : N), (0 : V)) ∈ R :=
  hR.closed2.zero_mem DN.interprets_terms DV.interprets_terms

theorem zero_mem_Dom : (0 : N) ∈ Dom R := mem_Dom hR.zero_mem

/-- Units are mapped to units. -/
theorem unit {u : N} {u' : V} (hu : (u, u') ∈ R) (hu1 : |DN.vv u| = 1) : |DV.vv u'| = 1 := by
  have hFN := DN.interprets_terms
  have hFV := DV.interprets_terms
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [DN.vv_zero, abs_zero] at hu1; exact zero_ne_one hu1
  have hu'0 : u' ≠ 0 := fun h => hu0 ((hR.closed2.eq_iff hu hR.zero_mem).mp h)
  have h1 : |DV.vv u'| ≤ 1 := (hR.O _ hu).mpr (le_of_eq hu1)
  have h2 : |DV.vv u'⁻¹| ≤ 1 := (hR.O _ (hR.closed2.inv_mem hFN hFV hu)).mpr (by
    show |DN.vv u⁻¹| ≤ 1
    rw [DN.vv_inv hu0, abs_inv, hu1, inv_one])
  rw [DV.vv_inv hu'0, abs_inv] at h2
  have hpos : 0 < |DV.vv u'| := abs_pos.mpr (DV.vv_ne_zero _ hu'0)
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)

/-- `R` maps absolute values of values through `ρ`. -/
theorem abs_vv (hρ : KElem DN DV ρ) {d : N} {d' : V} (hd : (d, d') ∈ R) (hd0 : d ≠ 0) :
    |DV.vv d'| = ρ |DN.vv d| := by
  have hFN := DN.interprets_terms
  have hFV := DV.interprets_terms
  have ha := DN.abs_vv_mem_K hd0
  have ha0 := DN.abs_vv_pos hd0
  have hπa := hR.π _ ha ha0 (hR.val d (mem_Dom hd) hd0)
  have hu := hR.closed2.div_mem hFN hFV hd hπa
  have hu1 : |DN.vv (d / DN.π |DN.vv d|)| = 1 := by
    rw [DN.vv_div (DN.π_ne_zero ha ha0.ne'), DN.vv_π _ ha ha0.ne', abs_div, abs_abs,
      div_self ha0.ne']
  have hu'1 := hR.unit hu hu1
  have hρa := hρ.mem_K _ ha
  have hρa0 : 0 < ρ |DN.vv d| := (hρ.pos_iff ha).mpr ha0
  rw [DV.vv_div (DV.π_ne_zero hρa hρa0.ne'), DV.vv_π _ hρa hρa0.ne', abs_div,
    abs_of_pos hρa0] at hu'1
  exact (div_eq_one_iff_eq hρa0.ne').mp hu'1

end Good

/-! ### Chains -/

/-- The union of a chain of good relations is good. -/
theorem Good.sUnion {c : Set (Set (N × V))} (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    (hg : ∀ R ∈ c, Good DN DV ρ R) : Good DN DV ρ (⋃₀ c) := by
  have hsub : ∀ R ∈ c, R ⊆ ⋃₀ c := fun R hR => Set.subset_sUnion_of_mem hR
  refine ⟨⟨PE2.sUnion hc hne (fun R hR => (hg R hR).closed2.pe), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f x hx
    obtain ⟨R₀, hR₀⟩ := hne
    choose R hR hxR using fun i => mem_Dom_sUnion.mp (hx i)
    obtain ⟨m, hm, -, hRm⟩ := SaturatedExtension.chain_bound (β := Set (N × V)) hc R₀ hR₀ R hR
    exact Dom_mono (hsub m hm) ((hg m hm).closed2.closed f x (fun i => Dom_mono (hRm i) (hxR i)))
  · intro p hp
    obtain ⟨R, hR, hpR⟩ := Set.mem_sUnion.mp hp
    exact (hg R hR).O p hpR
  · intro x hx hxK
    obtain ⟨R, hR, hxR⟩ := mem_Dom_sUnion.mp hx
    exact hsub R hR ((hg R hR).K x hxR hxK)
  · intro x hxK hx0 hx
    obtain ⟨R, hR, hxR⟩ := mem_Dom_sUnion.mp hx
    exact hsub R hR ((hg R hR).π x hxK hx0 hxR)
  · intro y hy hy1
    obtain ⟨R, hR, hyR⟩ := mem_Dom_sUnion.mp hy
    obtain ⟨k, hk, hkK, hyk⟩ := (hg R hR).res y hyR hy1
    exact ⟨k, Dom_mono (hsub R hR) hk, hkK, hyk⟩
  · intro y hy hy0
    obtain ⟨R, hR, hyR⟩ := mem_Dom_sUnion.mp hy
    exact Dom_mono (hsub R hR) ((hg R hR).val y hyR hy0)

/-! ### The two one-generator steps -/

/-- The residual step: an element of `K(N)` outside the domain can be added. -/
theorem Good.residual (hstep : ResidualStep hT hexp) (hρ : KElem DN DV ρ) {R : Set (N × V)}
    (hR : Good DN DV ρ R) {c : N} (hc : c ∈ DN.K) (hcR : c ∉ Dom R) :
    ∃ R', Good DN DV ρ R' ∧ R ⊆ R' ∧ c ∈ Dom R' := by
  have : N ⊨ T := DN.models_T
  have : V ⊨ T := DV.models_T
  have hFN := DN.interprets_terms
  have hFV := DV.interprets_terms
  let D := domSub hR.closed2
  let f := domEmb hR.closed2
  have hfR : ∀ x : D, ((x : N), f x) ∈ R := domEmb_mem hR.closed2
  have hfK : ∀ x : D, (x : N) ∈ DN.K → f x = ρ x := fun x hx =>
    domEmb_eq hR.closed2 (hR.K _ x.2 hx)
  have hc0 : c ≠ 0 := fun h => hcR (h ▸ hR.zero_mem_Dom)
  -- the hypotheses of the cited step
  have hO : ∀ x : D, |DV.vv (f x)| ≤ 1 ↔ |DN.vv x| ≤ 1 := fun x => hR.O _ (hfR x)
  have hK : ∀ x : D, (x : N) ∈ DN.K → f x ∈ DV.K := fun x hx => by
    rw [hfK x hx]; exact hρ.mem_K _ hx
  have hres : ∀ y : D, |DN.vv y| = 1 → ∃ k : D, (k : N) ∈ DN.K ∧ |DN.vv ((y : N) - k)| < 1 := by
    intro y hy
    obtain ⟨k, hk, hkK, hyk⟩ := hR.res y y.2 hy
    exact ⟨⟨k, hk⟩, hkK, hyk⟩
  have hnew : ∀ y : D, ¬ |DN.vv ((y : N) - c)| < 1 := by
    intro y hyc
    have hy1 : |DN.vv (y : N)| = 1 :=
      DN.unit_of_close (DN.abs_vv_of_mem hc hc0) (DN.close_symm hyc)
    obtain ⟨k, hk, hkK, hyk⟩ := hR.res y y.2 hy1
    have : c = k := DN.eq_of_close_K hc hkK (DN.close_trans (DN.close_symm hyc) hyk)
    exact hcR (this ▸ hk)
  have htype : ∀ {n : ℕ} (φ : L.Formula (Fin (n + 1))) (ks : Fin n → D),
      (∀ i, ((ks i : D) : N) ∈ DN.K) →
      (φ.Realize (Fin.snoc (fun i => ((ks i : D) : N)) c) ↔
        φ.Realize (Fin.snoc (fun i => f (ks i)) (ρ c))) := by
    intro n φ ks hks
    let z : Fin (n + 1) → N × V := Fin.snoc (fun i => (((ks i : D) : N), f (ks i))) (c, ρ c)
    have hz : ∀ i, z i ∈ graphK DN ρ := fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [z, Fin.snoc_last]; exact mem_graphK hc
      · simp only [z, Fin.snoc_castSucc]
        exact ⟨hks j, hfK _ (hks j)⟩
    have h := hρ.pe φ z hz
    have e₁ : Prod.fst ∘ z = Fin.snoc (fun i => ((ks i : D) : N)) c := by
      simp only [z, Fin.comp_snoc]; rfl
    have e₂ : Prod.snd ∘ z = Fin.snoc (fun i => f (ks i)) (ρ c) := by
      simp only [z, Fin.comp_snoc]; rfl
    rwa [e₁, e₂] at h
  obtain ⟨f', hf'ext, hf'c, hf'O, hf'val, hf'res⟩ :=
    hstep N V DN DV D f hO hK hres c (ρ c) hc (hρ.mem_K c hc) hnew htype
  -- the new relation
  let D' := Substructure.closure L (insert c (D : Set N))
  have hDD' : (Dom R : Set N) ⊆ D' := fun x hx =>
    Substructure.subset_closure (Set.mem_insert_of_mem _ hx)
  have hR'c : Closed2 (L := L) (graphOf f') := closed2_graphOf hT.qe f'
  have hDom' : Dom (graphOf f') = (D' : Set N) := Dom_graphOf f'
  have hRR' : R ⊆ graphOf f' := subset_graphOf hR.closed2 f' hDD' (fun x => hf'ext x)
  have hcD' : c ∈ D' := Substructure.subset_closure (Set.mem_insert _ _)
  -- the closure of `c` and `K ∩ D` lies in `K`, and `f'` agrees with `ρ` there
  let C := Substructure.closure L (insert c {k : N | k ∈ D ∧ k ∈ DN.K})
  have hCD' : (C : Set N) ⊆ D' :=
    Substructure.closure_mono (Set.insert_subset_insert (fun k hk => hk.1))
  have hC : ∀ z ∈ C, z ∈ DN.K ∧ (z, ρ z) ∈ graphOf f' := by
    intro z hz
    refine Substructure.closure_induction (p := fun z => z ∈ DN.K ∧ (z, ρ z) ∈ graphOf f') hz
      ?_ ?_
    · intro x hx
      rcases hx with rfl | ⟨hxD, hxK⟩
      · refine ⟨hc, ?_⟩
        rw [mem_graphOf_iff]
        exact ⟨hcD', hf'c⟩
      · exact ⟨hxK, hRR' (hR.K x hxD hxK)⟩
    · intro n g xs hxs
      have hK' : ∀ i, xs i ∈ DN.K := fun i => (hxs i).1
      refine ⟨DN.K_closed g xs hK', ?_⟩
      rw [hρ.map_funMap g xs hK']
      exact hR'c.funMap_mem g xs (ρ ∘ xs) (fun i => (hxs i).2)
  refine ⟨graphOf f', ⟨hR'c, ?_, ?_, ?_, ?_, ?_⟩, hRR', hDom' ▸ hcD'⟩
  · rintro _ ⟨z, rfl⟩
    exact hf'O z
  · intro k hk hkK
    rw [hDom'] at hk
    by_cases hk0 : k = 0
    · subst hk0
      exact hRR' (hR.K 0 hR.zero_mem_Dom DN.K.zero_mem)
    obtain ⟨k', hk'C, hkk'⟩ := hf'res ⟨k, hk⟩ (DN.abs_vv_of_mem hkK hk0)
    have hk'K := (hC k' hk'C).1
    have : k = k' := DN.eq_of_close_K hkK hk'K hkk'
    rw [this]
    exact (hC k' hk'C).2
  · intro c₀ hc₀ hc₀0 hπ
    rw [hDom'] at hπ
    obtain ⟨x, hx0, hxv⟩ := hf'val ⟨_, hπ⟩ (DN.π_pos hc₀ hc₀0).ne'
    have hxv' : c₀ = |DN.vv (x : N)| := by
      rw [← hxv]; exact (DN.abs_vv_π hc₀ hc₀0).symm
    have hπR : DN.π c₀ ∈ Dom R := by rw [hxv']; exact hR.val x x.2 hx0
    exact hRR' (hR.π c₀ hc₀ hc₀0 hπR)
  · intro y hy hy1
    rw [hDom'] at hy
    obtain ⟨k, hkC, hyk⟩ := hf'res ⟨y, hy⟩ hy1
    exact ⟨k, hDom' ▸ hCD' hkC, (hC k hkC).1, hyk⟩
  · intro y hy hy0
    rw [hDom'] at hy
    obtain ⟨x, hx0, hxv⟩ := hf'val ⟨y, hy⟩ hy0
    have : DN.π |DN.vv y| = DN.π |DN.vv (x : N)| := by rw [show |DN.vv y| = _ from hxv]
    rw [this]
    exact Dom_mono hRR' (hR.val x x.2 hx0)

/-- The valuational step: `π c` for `c ∈ K(N)⁺` outside the domain can be added. -/
theorem Good.valuational (hstep : ValuationalStep hT hexp) (hρ : KElem DN DV ρ)
    (gN : NamedFieldPowers N hT.graph) (gV : NamedFieldPowers V hT.graph) {R : Set (N × V)}
    (hR : Good DN DV ρ R) {c : N} (hc : c ∈ DN.K) (hc0 : 0 < c) (hcR : DN.π c ∉ Dom R) :
    ∃ R', Good DN DV ρ R' ∧ R ⊆ R' ∧ DN.π c ∈ Dom R' ∧
      (∀ k ∈ Dom R', k ∈ DN.K → k ∈ Dom R) ∧
      (∀ y ∈ Dom R', y ≠ 0 → ∃ w ∈ Dom R, ∃ e : E, w ≠ 0 ∧ |DN.vv y| = |DN.vv w| * pw gN e c) := by
  have : N ⊨ T := DN.models_T
  have : V ⊨ T := DV.models_T
  have hFN := DN.interprets_terms
  have hFV := DV.interprets_terms
  let D := domSub hR.closed2
  let f := domEmb hR.closed2
  have hfR : ∀ x : D, ((x : N), f x) ∈ R := domEmb_mem hR.closed2
  have hρc := hρ.mem_K c hc
  have hρc0 : 0 < ρ c := (hρ.pos_iff hc).mpr hc0
  have hπc0 : 0 < DN.π c := DN.π_pos hc hc0
  have hπρc0 : 0 < DV.π (ρ c) := DV.π_pos hρc hρc0
  -- values of the powers of `π c` and of `π (ρ c)`
  have hvN : ∀ e, DN.vv (pw gN e (DN.π c)) = pw gN e c := fun e => DN.vv_pw_π gN e hc hc0
  have hvV : ∀ e, DV.vv (pw gV e (DV.π (ρ c))) = ρ (pw gN e c) := fun e => by
    rw [DV.vv_pw_π gV e hρc hρc0, hρ.map_pw gN gV e hc]
  -- the hypotheses of the cited step
  have hO : ∀ x : D, |DV.vv (f x)| ≤ 1 ↔ |DN.vv x| ≤ 1 := fun x => hR.O _ (hfR x)
  have hspan : ∀ (d : D) (e : E), (d : N) ≠ 0 → e ≠ 0 →
      |DN.vv d| ≠ DN.vv (pw gN e (DN.π c)) := by
    intro d e hd he hde
    rw [hvN] at hde
    have h1 : DN.π (pw gN e c) ∈ Dom R := by rw [← hde]; exact hR.val d d.2 hd
    rw [DN.π_pw gN e hc hc0] at h1
    have h2 := pw_mem_of_closed hT gN (Dom R) (fun g x hx => hR.closed2.closed g x hx) e⁻¹ h1
    rw [pw_inv_pw gN he hπc0] at h2
    exact hcR h2
  have horder : ∀ (d : D) (e : E), (d : N) ≠ 0 →
      (|DN.vv d| * DN.vv (pw gN e (DN.π c)) < 1 ↔
        |DV.vv (f d)| * DV.vv (pw gV e (DV.π (ρ c))) < 1) := by
    intro d e hd
    rw [hvN, hvV, hR.abs_vv hρ (hfR d) hd]
    have ha := DN.abs_vv_mem_K hd
    have hp := DN.pw_mem_K gN e hc
    rw [← hρ.map_mul ha hp, ← hρ.map_one, hρ.lt_iff (DN.K.mul_mem ha hp) DN.K.one_mem]
  obtain ⟨f', hf'ext, hf'x, hf'O, hf'res, hf'val⟩ :=
    hstep N V DN DV gN gV D f hO (DN.π c) (DV.π (ρ c)) hπc0 hπρc0 hspan horder
  -- the new relation
  let D' := Substructure.closure L (insert (DN.π c) (D : Set N))
  have hDD' : (Dom R : Set N) ⊆ D' := fun x hx =>
    Substructure.subset_closure (Set.mem_insert_of_mem _ hx)
  have hR'c : Closed2 (L := L) (graphOf f') := closed2_graphOf hT.qe f'
  have hDom' : Dom (graphOf f') = (D' : Set N) := Dom_graphOf f'
  have hRR' : R ⊆ graphOf f' := subset_graphOf hR.closed2 f' hDD' (fun x => hf'ext x)
  have hπcD' : DN.π c ∈ D' := Substructure.subset_closure (Set.mem_insert _ _)
  have hπcR' : (DN.π c, DV.π (ρ c)) ∈ graphOf f' := by
    rw [mem_graphOf_iff]; exact ⟨hπcD', hf'x⟩
  -- units of `D'` are close to units of `D`
  have hunit : ∀ y : D', |DN.vv (y : N)| = 1 →
      ∃ k ∈ Dom R, k ∈ DN.K ∧ |DN.vv ((y : N) - k)| < 1 := by
    intro y hy1
    obtain ⟨w, hyw⟩ := hf'res y hy1
    have hw1 : |DN.vv (w : N)| = 1 := DN.unit_of_close hy1 hyw
    obtain ⟨k, hk, hkK, hwk⟩ := hR.res w w.2 hw1
    exact ⟨k, hk, hkK, DN.close_trans hyw hwk⟩
  -- the values of `D'`
  have hvals : ∀ y : D', (y : N) ≠ 0 → ∃ (w : D) (e : E), (w : N) ≠ 0 ∧
      |DN.vv (y : N)| = |DN.vv (w : N)| * pw gN e c ∧
      DN.π |DN.vv (y : N)| = DN.π |DN.vv (w : N)| * pw gN e (DN.π c) := by
    intro y hy0
    obtain ⟨w, e, hw0, hyw⟩ := hf'val y hy0
    rw [hvN] at hyw
    refine ⟨w, e, hw0, hyw, ?_⟩
    rw [hyw, DN.π_mul _ (DN.abs_vv_mem_K hw0) _ (DN.pw_mem_K gN e hc)
      (DN.abs_vv_pos hw0).ne' (pw_pos gN e hc0).ne', DN.π_pw gN e hc hc0]
  -- the new points of `K`: none
  have hKnew : ∀ k ∈ Dom (graphOf f'), k ∈ DN.K → k ∈ Dom R := by
    intro k hk hkK
    rw [hDom'] at hk
    by_cases hk0 : k = 0
    · subst hk0
      exact hR.zero_mem_Dom
    obtain ⟨k', hk', hk'K, hkk'⟩ := hunit ⟨k, hk⟩ (DN.abs_vv_of_mem hkK hk0)
    have : k = k' := DN.eq_of_close_K hkK hk'K hkk'
    rw [this]
    exact hk'
  refine ⟨graphOf f', ⟨hR'c, ?_, ?_, ?_, ?_, ?_⟩, hRR', hDom' ▸ hπcD', hKnew, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hf'O z
  · intro k hk hkK
    exact hRR' (hR.K k (hKnew k hk hkK) hkK)
  · intro c₀ hc₀ hc₀0 hπ
    rw [hDom'] at hπ
    obtain ⟨w, e, hw0, hv, hπv⟩ := hvals ⟨_, hπ⟩ (DN.π_pos hc₀ hc₀0).ne'
    simp only [DN.abs_vv_π hc₀ hc₀0] at hv hπv
    have ha := DN.abs_vv_mem_K hw0
    have ha0 := DN.abs_vv_pos hw0
    have hp := DN.pw_mem_K gN e hc
    have hp0 := pw_pos gN e hc0
    have hπa := hRR' (hR.π _ ha ha0 (hR.val w w.2 hw0))
    have hpw := hR'c.pw_mem hT gN gV e hπcR'
    have hprod := hR'c.mul_mem hFN hFV hπa hpw
    rw [← hπv] at hprod
    have hρa := hρ.mem_K _ ha
    have hρp := hρ.mem_K _ hp
    have hρa0 : 0 < ρ |DN.vv (w : N)| := (hρ.pos_iff ha).mpr ha0
    have hρp0 : 0 < ρ (pw gN e c) := (hρ.pos_iff hp).mpr hp0
    have : DV.π (ρ |DN.vv (w : N)|) * pw gV e (DV.π (ρ c)) = DV.π (ρ c₀) := by
      rw [← DV.π_pw gV e hρc hρc0, ← hρ.map_pw gN gV e hc,
        ← DV.π_mul _ hρa _ hρp hρa0.ne' hρp0.ne', ← hρ.map_mul ha hp, ← hv]
    rwa [this] at hprod
  · intro y hy hy1
    rw [hDom'] at hy
    obtain ⟨k, hk, hkK, hyk⟩ := hunit ⟨y, hy⟩ hy1
    exact ⟨k, Dom_mono hRR' hk, hkK, hyk⟩
  · intro y hy hy0
    rw [hDom'] at hy
    obtain ⟨w, e, hw0, -, hπv⟩ := hvals ⟨y, hy⟩ hy0
    simp only at hπv
    rw [hπv]
    have hπa := hRR' (hR.π _ (DN.abs_vv_mem_K hw0) (DN.abs_vv_pos hw0) (hR.val w w.2 hw0))
    have hpw := hR'c.pw_mem hT gN gV e hπcR'
    exact mem_Dom (hR'c.mul_mem hFN hFV hπa hpw)
  · intro y hy hy0
    rw [hDom'] at hy
    obtain ⟨w, e, hw0, hv, -⟩ := hvals ⟨y, hy⟩ hy0
    exact ⟨w, w.2, e, hw0, hv⟩

/-! ### The construction -/

/-- (★): a good relation extends to a good relation whose domain contains `K(N)` and
`π(K(N)⁺)`. Assumes the cited residual and valuational steps. -/
theorem star_construction (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    (gN : NamedFieldPowers N hT.graph) (gV : NamedFieldPowers V hT.graph)
    (hρ : KElem DN DV ρ) {G : Set (N × V)} (hG : Good DN DV ρ G) :
    ∃ R, G ⊆ R ∧ Good DN DV ρ R ∧ (∀ c ∈ DN.K, c ∈ Dom R) ∧
      (∀ c ∈ DN.K, 0 < c → DN.π c ∈ Dom R) := by
  let P : Set (Set (N × V)) := {R | Good DN DV ρ R ∧ G ⊆ R}
  obtain ⟨R, hGR, hmax⟩ := zorn_subset_nonempty P (fun c hcP hc hne =>
    ⟨⋃₀ c, ⟨Good.sUnion hc hne (fun R hR => (hcP hR).1),
      fun g hg => by
        obtain ⟨R₀, hR₀⟩ := hne
        exact Set.mem_sUnion.mpr ⟨R₀, hR₀, (hcP hR₀).2 hg⟩⟩,
      fun R hR => Set.subset_sUnion_of_mem hR⟩) G ⟨hG, subset_rfl⟩
  have hR : Good DN DV ρ R := hmax.prop.1
  refine ⟨R, hGR, hR, ?_, ?_⟩
  · intro c hc
    by_contra hcR
    obtain ⟨R', hR', hRR', hcR'⟩ := hR.residual hres hρ hc hcR
    exact hcR (Dom_mono (hmax.2 ⟨hR', hGR.trans hRR'⟩ hRR') hcR')
  · intro c hc hc0
    by_contra hcR
    obtain ⟨R', hR', hRR', hcR', -, -⟩ := hR.valuational hval hρ gN gV hc hc0 hcR
    exact hcR (Dom_mono (hmax.2 ⟨hR', hGR.trans hRR'⟩ hRR') hcR')

/-- The output of (★) gives the hypotheses of the final stage: `R` is defined on `K(N)` with values
in `K(V)`, and respects `π`, `exp` and `log` on `K(N)`. -/
theorem Good.finalStage (hρ : KElem DN DV ρ) {R : Set (N × V)} (hR : Good DN DV ρ R)
    (hKR : ∀ c ∈ DN.K, c ∈ Dom R) (hπR : ∀ c ∈ DN.K, 0 < c → DN.π c ∈ Dom R)
    (hρexp : ∀ c ∈ DN.K, ρ (DN.exp c) = DV.exp (ρ c))
    (hρlog : ∀ c ∈ DN.K, ρ (DN.log c) = DV.log (ρ c)) :
    (∀ c ∈ DN.K, ∃ c', (c, c') ∈ R ∧ c' ∈ DV.K) ∧
    (∀ c c', c ∈ DN.K → (c, c') ∈ R → (DN.π c, DV.π c') ∈ R) ∧
    (∀ c c', c ∈ DN.K → (c, c') ∈ R → (DN.exp c, DV.exp c') ∈ R) ∧
    (∀ c c', c ∈ DN.K → (c, c') ∈ R → (DN.log c, DV.log c') ∈ R) := by
  have hFN := DN.interprets_terms
  have hFV := DV.interprets_terms
  have hRρ : ∀ c c', c ∈ DN.K → (c, c') ∈ R → c' = ρ c := fun c c' hc hcc' =>
    PE2.functional hR.closed2.pe hcc' (hR.K c (hKR c hc) hc)
  have hρ0 : ρ 0 = 0 := (hρ.closed2.zero_mem hFN hFV).2.symm
  refine ⟨fun c hc => ⟨ρ c, hR.K c (hKR c hc) hc, hρ.mem_K c hc⟩, ?_, ?_, ?_⟩
  · intro c c' hc hcc'
    rw [hRρ c c' hc hcc']
    rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · have hnK : -c ∈ DN.K := DN.K.neg_mem hc
      have hn0 : 0 < -c := neg_pos.mpr hneg
      have h1 := hR.closed2.neg_mem hFN hFV (hR.π (-c) hnK hn0 (hπR _ hnK hn0))
      have hρneg : ρ (-c) = -ρ c :=
        (hρ.closed2.neg_mem hFN hFV (mem_graphK (ρ := ρ) hc)).2.symm
      have hρc0 : ρ c ≠ 0 := by
        intro h
        have := (hρ.closed2.eq_iff (mem_graphK (ρ := ρ) hc) (hρ.closed2.zero_mem hFN hFV)).mp h
        exact hneg.ne this
      have e1 : -DN.π (-c) = DN.π c := by rw [DN.π_neg hc hneg.ne, neg_neg]
      have e2 : -DV.π (ρ (-c)) = DV.π (ρ c) := by
        rw [hρneg, DV.π_neg (hρ.mem_K c hc) hρc0, neg_neg]
      rw [e1, e2] at h1
      exact h1
    · rw [hρ0, DN.π_zero, DV.π_zero]
      exact hR.zero_mem
    · exact hR.π c hc hpos (hπR c hc hpos)
  · intro c c' hc hcc'
    rw [hRρ c c' hc hcc', ← hρexp c hc]
    have he : DN.exp c ∈ DN.K := DN.exp_mem c hc
    exact hR.K _ (hKR _ he) he
  · intro c c' hc hcc'
    rw [hRρ c c' hc hcc', ← hρlog c hc]
    have he : DN.log c ∈ DN.K := DN.log_mem c hc
    exact hR.K _ (hKR _ he) he

/-- The graph of `ρ` on `K(N)` satisfies the invariants of (★). -/
theorem KElem.good_graphK (hρ : KElem DN DV ρ) : Good DN DV ρ (graphK DN ρ) := by
  refine ⟨hρ.closed2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, c'⟩ ⟨hc, hc'⟩
    simp only at hc hc' ⊢
    rw [hc']
    exact iff_of_true (DV.abs_vv_le_one_of_mem _ (hρ.mem_K c hc)) (DN.abs_vv_le_one_of_mem c hc)
  · intro c hc _
    exact mem_graphK (by rwa [Dom_graphK] at hc)
  · intro c hc hc0 hπ
    rw [Dom_graphK] at hπ
    have h1 : |DN.vv (DN.π c)| = 1 := DN.abs_vv_of_mem hπ (DN.π_pos hc hc0).ne'
    rw [DN.abs_vv_π hc hc0] at h1
    subst h1
    have hρ1 : ρ 1 = 1 := hρ.map_one
    rw [hρ1, DN.π_one, DV.π_one]
    have := mem_graphK (ρ := ρ) DN.K.one_mem
    rwa [hρ1] at this
  · intro y hy hy1
    refine ⟨y, hy, by rwa [Dom_graphK] at hy, ?_⟩
    rw [sub_self, DN.vv_zero, abs_zero]
    exact zero_lt_one
  · intro y hy hy0
    rw [Dom_graphK] at hy ⊢
    rw [DN.abs_vv_of_mem hy hy0, DN.π_one]
    exact DN.K.one_mem

end Star

end PseudoExp.Section2
