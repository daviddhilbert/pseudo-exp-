module

public import PseudoExpSection2.FlatSyntax

/-!
# Two-sorted structures for `L_TΓ^♭`

An `L_TΓ^♭`-structure has two carriers, `V` for the sort `VF` and `G` for the sort `Γ`, each with an
`L_T`-structure, and the interpretations of `K`, `vv : VF → Γ`, `ac`, `π : Γ → VF`, and `exp`,
`log` on both sorts (`FlatData`). `FForm.Sat` is satisfaction of the formulas of `FlatSyntax` in
such a structure; the variables of sort `Γ` range over `G`.

`FlatIso` is an isomorphism of `L_TΓ^♭`-structures; it preserves satisfaction (`FlatIso.sat_iff`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure

universe u

variable {L : Language.{u, u}}

/-- The symbols of `L_TΓ^♭` beyond the two copies of `L_T`: `K`, `vv`, `ac`, `π`, and `exp`, `log`
on both sorts, interpreted on `V` (sort `VF`) and `G` (sort `Γ`). -/
structure FlatData (V G : Type u) where
  K : Set V
  vv : V → G
  ac : V → V
  π : G → V
  expV : V → V
  logV : V → V
  expG : G → G
  logG : G → G

/-- The carrier of a sort. -/
@[reducible, expose] def FCar (V G : Type u) : FSort → Type u
  | .vf => V
  | .g => G

section Sat

variable {V G : Type u} [L.Structure V] [L.Structure G] (S : FlatData V G)

/-- The value of a term in an `L_TΓ^♭`-structure. -/
@[expose] def FTerm.eval {nv ng : ℕ} (xv : Fin nv → V) (xg : Fin ng → G) :
    {s : FSort} → FTerm L nv ng s → FCar V G s
  | _, .varV i => xv i
  | _, .varG j => xg j
  | _, .funV f ts => funMap (L := L) (M := V) f (fun i => (ts i).eval xv xg)
  | _, .funG f ts => funMap (L := L) (M := G) f (fun i => (ts i).eval xv xg)
  | _, .vv t => S.vv (t.eval xv xg)
  | _, .ac t => S.ac (t.eval xv xg)
  | _, .pi t => S.π (t.eval xv xg)
  | _, .expV t => S.expV (t.eval xv xg)
  | _, .logV t => S.logV (t.eval xv xg)
  | _, .expG t => S.expG (t.eval xv xg)
  | _, .logG t => S.logG (t.eval xv xg)

/-- Satisfaction of a formula in an `L_TΓ^♭`-structure. -/
@[expose] def FForm.Sat : {nv ng : ℕ} → FForm L nv ng → (Fin nv → V) → (Fin ng → G) → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .equal t t', xv, xg => t.eval S xv xg = t'.eval S xv xg
  | _, _, .relV R ts, xv, xg => RelMap (L := L) (M := V) R (fun i => (ts i).eval S xv xg)
  | _, _, .relG R ts, xv, xg => RelMap (L := L) (M := G) R (fun i => (ts i).eval S xv xg)
  | _, _, .K t, xv, xg => t.eval S xv xg ∈ S.K
  | _, _, .imp φ ψ, xv, xg => φ.Sat xv xg → ψ.Sat xv xg
  | _, _, .allV φ, xv, xg => ∀ x : V, φ.Sat (Fin.snoc xv x) xg
  | _, _, .allG φ, xv, xg => ∀ x : G, φ.Sat xv (Fin.snoc xg x)

namespace FForm

variable {nv ng : ℕ}

theorem sat_neg (φ : FForm L nv ng) (xv : Fin nv → V) (xg : Fin ng → G) :
    φ.neg.Sat S xv xg ↔ ¬φ.Sat S xv xg := Iff.rfl

theorem sat_conj (φ ψ : FForm L nv ng) (xv : Fin nv → V) (xg : Fin ng → G) :
    (φ.conj ψ).Sat S xv xg ↔ φ.Sat S xv xg ∧ ψ.Sat S xv xg := by
  show ¬(φ.Sat S xv xg → ¬ψ.Sat S xv xg) ↔ _
  tauto

theorem sat_disj (φ ψ : FForm L nv ng) (xv : Fin nv → V) (xg : Fin ng → G) :
    (φ.disj ψ).Sat S xv xg ↔ φ.Sat S xv xg ∨ ψ.Sat S xv xg := by
  show (¬φ.Sat S xv xg → ψ.Sat S xv xg) ↔ _
  tauto

theorem sat_imp (φ ψ : FForm L nv ng) (xv : Fin nv → V) (xg : Fin ng → G) :
    (FForm.imp φ ψ).Sat S xv xg ↔ (φ.Sat S xv xg → ψ.Sat S xv xg) := Iff.rfl

theorem sat_allOf (l : List (FForm L nv ng)) (xv : Fin nv → V) (xg : Fin ng → G) :
    (allOf l).Sat S xv xg ↔ ∀ φ ∈ l, φ.Sat S xv xg := by
  induction l with
  | nil => exact ⟨fun _ φ h => absurd h List.not_mem_nil, fun _ h => h⟩
  | cons φ l ih =>
    simp only [allOf, List.foldr_cons, List.forall_mem_cons] at ih ⊢
    rw [sat_conj, ih]

theorem sat_anyOf (l : List (FForm L nv ng)) (xv : Fin nv → V) (xg : Fin ng → G) :
    (anyOf l).Sat S xv xg ↔ ∃ φ ∈ l, φ.Sat S xv xg := by
  induction l with
  | nil => exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | cons φ l ih =>
    simp only [anyOf, List.foldr_cons, List.exists_mem_cons_iff] at ih ⊢
    rw [sat_disj, ih]

/-- Universal closure over all the variables of sort `VF`. -/
@[expose] def closeAV : {k : ℕ} → FForm L k ng → FForm L 0 ng
  | 0, φ => φ
  | _ + 1, φ => closeAV (FForm.allV φ)

/-- Universal closure over all the variables of sort `Γ`. -/
@[expose] def closeAG : {l : ℕ} → FForm L nv l → FForm L nv 0
  | 0, φ => φ
  | _ + 1, φ => closeAG (FForm.allG φ)

theorem sat_closeAV : ∀ {k : ℕ} (φ : FForm L k ng) (xg : Fin ng → G),
    (closeAV φ).Sat S Fin.elim0 xg ↔ ∀ xv : Fin k → V, φ.Sat S xv xg
  | 0, φ, xg => ⟨fun h xv => Subsingleton.elim Fin.elim0 xv ▸ h, fun h => h _⟩
  | k + 1, φ, xg => by
    show (closeAV (FForm.allV φ)).Sat S Fin.elim0 xg ↔ _
    rw [sat_closeAV (FForm.allV φ)]
    constructor
    · intro h ys
      have := h (Fin.init ys) (ys (Fin.last k))
      rw [Fin.snoc_init_self] at this
      exact this
    · intro h xs x
      exact h _

theorem sat_closeAG : ∀ {l : ℕ} (φ : FForm L nv l) (xv : Fin nv → V),
    (closeAG φ).Sat S xv Fin.elim0 ↔ ∀ xg : Fin l → G, φ.Sat S xv xg
  | 0, φ, xv => ⟨fun h xg => Subsingleton.elim Fin.elim0 xg ▸ h, fun h => h _⟩
  | l + 1, φ, xv => by
    show (closeAG (FForm.allG φ)).Sat S xv Fin.elim0 ↔ _
    rw [sat_closeAG (FForm.allG φ)]
    constructor
    · intro h ys
      have := h (Fin.init ys) (ys (Fin.last l))
      rw [Fin.snoc_init_self] at this
      exact this
    · intro h xs x
      exact h _

end FForm

/-- A sentence (no free variables) holds in the structure. -/
@[expose] def FlatData.Models (φ : FForm L 0 0) : Prop := φ.Sat S Fin.elim0 Fin.elim0

/-- The structure is a model of a set of sentences. -/
@[expose] def FlatData.ModelsTheory (Th : Set (FForm L 0 0)) : Prop := ∀ φ ∈ Th, S.Models φ

/-- The universal closure of a formula holds exactly when the formula holds everywhere. -/
theorem FlatData.models_closeA {k l : ℕ} (φ : FForm L k l) :
    S.Models (FForm.closeAV (FForm.closeAG φ)) ↔ ∀ (xv : Fin k → V) (xg : Fin l → G),
      φ.Sat S xv xg := by
  rw [FlatData.Models, FForm.sat_closeAV]
  exact forall_congr' fun xv => FForm.sat_closeAG S φ xv

end Sat

/-! ### Isomorphisms -/

section Iso

variable {V G V' G' : Type u} [L.Structure V] [L.Structure G] [L.Structure V'] [L.Structure G']

variable (L) in
/-- An isomorphism of `L_TΓ^♭`-structures. -/
structure FlatIso (S : FlatData V G) (S' : FlatData V' G') where
  eV : V ≃ V'
  eG : G ≃ G'
  funV : ∀ {n} (f : L.Functions n) (x : Fin n → V), eV (funMap f x) = funMap f (eV ∘ x)
  funG : ∀ {n} (f : L.Functions n) (x : Fin n → G), eG (funMap f x) = funMap f (eG ∘ x)
  relV : ∀ {n} (R : L.Relations n) (x : Fin n → V), RelMap R (eV ∘ x) ↔ RelMap R x
  relG : ∀ {n} (R : L.Relations n) (x : Fin n → G), RelMap R (eG ∘ x) ↔ RelMap R x
  K : ∀ x, eV x ∈ S'.K ↔ x ∈ S.K
  vv : ∀ x, eG (S.vv x) = S'.vv (eV x)
  ac : ∀ x, eV (S.ac x) = S'.ac (eV x)
  π : ∀ γ, eV (S.π γ) = S'.π (eG γ)
  expV : ∀ x, eV (S.expV x) = S'.expV (eV x)
  logV : ∀ x, eV (S.logV x) = S'.logV (eV x)
  expG : ∀ γ, eG (S.expG γ) = S'.expG (eG γ)
  logG : ∀ γ, eG (S.logG γ) = S'.logG (eG γ)

variable {S : FlatData V G} {S' : FlatData V' G'}

/-- The isomorphism on the carrier of a sort. -/
@[expose] def FlatIso.map (e : FlatIso L S S') : (s : FSort) → FCar V G s → FCar V' G' s
  | .vf => e.eV
  | .g => e.eG

theorem FlatIso.eval (e : FlatIso L S S') {nv ng : ℕ} (xv : Fin nv → V) (xg : Fin ng → G)
    {s : FSort} (t : FTerm L nv ng s) :
    t.eval S' (e.eV ∘ xv) (e.eG ∘ xg) = e.map s (t.eval S xv xg) := by
  induction t with
  | varV i => rfl
  | varG j => rfl
  | funV f ts ih =>
    show funMap f (fun i => (ts i).eval S' _ _) = e.eV (funMap f _)
    rw [e.funV]
    congr 1
    funext i
    exact ih i
  | funG f ts ih =>
    show funMap f (fun i => (ts i).eval S' _ _) = e.eG (funMap f _)
    rw [e.funG]
    congr 1
    funext i
    exact ih i
  | vv t ih => show S'.vv (t.eval S' _ _) = e.eG (S.vv _); rw [e.vv, ih]; rfl
  | ac t ih => show S'.ac (t.eval S' _ _) = e.eV (S.ac _); rw [e.ac, ih]; rfl
  | pi t ih => show S'.π (t.eval S' _ _) = e.eV (S.π _); rw [e.π, ih]; rfl
  | expV t ih => show S'.expV (t.eval S' _ _) = e.eV (S.expV _); rw [e.expV, ih]; rfl
  | logV t ih => show S'.logV (t.eval S' _ _) = e.eV (S.logV _); rw [e.logV, ih]; rfl
  | expG t ih => show S'.expG (t.eval S' _ _) = e.eG (S.expG _); rw [e.expG, ih]; rfl
  | logG t ih => show S'.logG (t.eval S' _ _) = e.eG (S.logG _); rw [e.logG, ih]; rfl

theorem FlatIso.map_injective (e : FlatIso L S S') (s : FSort) : Function.Injective (e.map s) := by
  cases s
  · exact e.eV.injective
  · exact e.eG.injective

/-- An isomorphism preserves satisfaction. -/
theorem FlatIso.sat_iff (e : FlatIso L S S') : ∀ {nv ng : ℕ} (φ : FForm L nv ng)
    (xv : Fin nv → V) (xg : Fin ng → G), φ.Sat S' (e.eV ∘ xv) (e.eG ∘ xg) ↔ φ.Sat S xv xg
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .equal t t', xv, xg => by
    show t.eval S' _ _ = t'.eval S' _ _ ↔ _
    rw [e.eval, e.eval]
    exact (e.map_injective _).eq_iff
  | _, _, .relV R ts, xv, xg => by
    show RelMap R (fun i => (ts i).eval S' _ _) ↔ _
    simp only [e.eval]
    exact e.relV R _
  | _, _, .relG R ts, xv, xg => by
    show RelMap R (fun i => (ts i).eval S' _ _) ↔ _
    simp only [e.eval]
    exact e.relG R _
  | _, _, .K t, xv, xg => by
    show t.eval S' _ _ ∈ S'.K ↔ _
    rw [e.eval]
    exact e.K _
  | _, _, .imp φ ψ, xv, xg => by
    show (_ → _) ↔ (_ → _)
    rw [sat_iff e φ, sat_iff e ψ]
  | _, _, .allV φ, xv, xg => by
    show (∀ x : V', _) ↔ (∀ x : V, _)
    constructor
    · intro h x
      have := h (e.eV x)
      rw [← Fin.comp_snoc, sat_iff e φ] at this
      exact this
    · intro h x
      obtain ⟨y, rfl⟩ := e.eV.surjective x
      rw [← Fin.comp_snoc, sat_iff e φ]
      exact h y
  | _, _, .allG φ, xv, xg => by
    show (∀ x : G', _) ↔ (∀ x : G, _)
    constructor
    · intro h x
      have := h (e.eG x)
      rw [← Fin.comp_snoc, sat_iff e φ] at this
      exact this
    · intro h x
      obtain ⟨y, rfl⟩ := e.eG.surjective x
      rw [← Fin.comp_snoc, sat_iff e φ]
      exact h y

end Iso

end PseudoExp.Section2
