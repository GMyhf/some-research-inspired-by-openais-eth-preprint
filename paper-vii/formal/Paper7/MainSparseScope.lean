import Paper7.MainSparseCNF
import Paper7.MainLayoutScope

/-! Concrete incidence counts for the sparsified, OR-compiled and copied
ordinary source. A successful finite scope test constructs the physical
rows and reconstructs the complete marked leaf from the real scanners. -/

namespace Paper7.MainCNF
open scoped BigOperators
open DefinitionalCNF CNFCloning

variable {V:Type} [DecidableEq V]

omit [DecidableEq V] in
theorem site_count (C:CNF V) :
    Fintype.card (Σf,Inputs C f)=(C.map List.length).sum := by
  rw [Fintype.card_sigma]
  simp only [Inputs,Fintype.card_fin]
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map C List.length)

omit [DecidableEq V] in
theorem clause_sites (C:CNF V) (f:Fin C.length) :
    Fintype.card {j:(Σf,Inputs C f) // j.1=f}=C[f.val].length := by
  classical
  rw [← Fintype.card_fin C[f.val].length]
  apply Fintype.card_congr
  exact ⟨fun ⟨⟨g,j⟩,h⟩ => by change g=f at h; subst g; exact j,fun j => ⟨⟨f,j⟩,rfl⟩,
    fun ⟨⟨g,j⟩,h⟩ => by change g=f at h; subst g; rfl,fun _ => rfl⟩

private theorem count_clause (c:Clause V) (v:V) :
    (∑i:Fin c.length,if c[i.val].1=v then 1 else 0)=c.countP (fun l => decide (l.1=v)) := by
  induction c with
  | nil => simp
  | cons a c ih =>
    change (∑i:Fin (c.length+1),if (a::c)[i.val].1=v then 1 else 0)=_
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ,
      List.countP_cons,decide_eq_true_eq,ih]
    omega

theorem variable_sites (C:CNF V) (v:V) :
    Fintype.card {j:(Σf,Inputs C f) // coord C j=v}=occurrences C v := by
  classical
  rw [Fintype.card_subtype,Finset.card_filter, Fintype.sum_sigma]
  change (∑f:Fin C.length,∑j:Fin C[f.val].length,if C[f.val][j.val].1=v then 1 else 0)=_
  simp_rw [count_clause]
  rw [occurrences,List.countP_flatten,←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map C (fun c => c.countP (fun l => decide (l.1=v))))

theorem clone_site_bounds [Fintype V] (C:CNF V) :
    2*Fintype.card (Clone C)≤Fintype.card (Σf,Inputs (encode C) f) ∧
    Fintype.card (Σf,Inputs (encode C) f)≤3*Fintype.card (Clone C) := by
  rw [site_count]
  refine ⟨?_,occurrence_length _ _ (occurrence_three C)⟩
  rw [←List.length_flatten,←all_occurrences]
  calc
    _ = ∑_v:Clone C,2 := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun v _ => by
      change 2≤occurrences (encode C) v
      rw [CNFCloning.encode,occurrences_append,cycle_occurrences]; omega)

end Paper7.MainCNF

namespace Paper7.MainSparse
open scoped BigOperators Polynomial
open MainGroups MainLayout CNFCloning DefinitionalCNF

variable {V T R:Type} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T] [Nonempty T]

noncomputable abbrev prepared (G:Form V) := CNFCloning.encode (three G)
abbrev Site (G:Form V) := Σf,MainCNF.Inputs (prepared G) f
abbrev Plan (G:Form V) (r h:ℕ) := Packing T (Fin r) (Clone (three G)) (Site G)
  (Fin (prepared G).length) (Fin h) (MainCNF.coord (prepared G)) Sigma.fst

theorem real_scan [CommRing R] [Algebra ℚ R] (G:Form V) (w:V→Bool→R) (r lo k q:ℕ)
    [NeZero r] (nodes:T→ℚ) (inj:Function.Injective nodes) (nz:∀t,nodes t≠0)
    (space:12*(Fintype.card (Label T (Fin r)))^2≤Fintype.card (Site G))
    (bins:2*Fintype.card T*r^2≤Fintype.card (Clone (three G)))
    (jets:3*Fintype.card (Clone (three G))*k<Fintype.card T*(q+1))
    (p:ℚ) (positive:0≤p) (tail:(r:ℚ)*3*binomialTail (Fintype.card T) r lo k≤p*Fintype.card (Label T (Fin r))) :
    ∃h,∃P:Plan (T := T) G r h,
      (∀t g,r*P.size t g≤2*Fintype.card (Clone (three G))) ∧
      (∀t,(↑(∑g,(P.layout lo k t).count g):ℚ)≤2*p*Fintype.card (Clone (three G))) ∧
      preparedValue G w=∑t,∑j:Fin (q+1),algebraMap ℚ R (MainHermite.weight nodes inj (q+1) t j)*
        MainReconstruction.readJet (q+1) j (MainReconstruction.node (P.layout lo k t) q
          (P.physicalRow (alternator lo k) nodes) (nodes t) (MainCNF.factors (prepared G))
          (MainCNF.cloneWeight (three G) (gateWeights G w))) := by
  classical
  have rpos := NeZero.pos r
  have tpos := Fintype.card_pos (α := T)
  have Apos : 0<Fintype.card (Clone (three G)) := (by positivity : 0<2*Fintype.card T*r^2).trans_le bins
  letI : Nonempty (Clone (three G)) := Fintype.card_pos_iff.mp Apos
  have sizes := MainCNF.clone_site_bounds (three G)
  letI : Nonempty (Site G) := Fintype.card_pos_iff.mp ((by omega : 0<2*Fintype.card (Clone (three G))).trans_le sizes.1)
  have varCount (x:Clone (three G)) : Fintype.card {j:Site G // MainCNF.coord (prepared G) j=x}≤3 :=
    (MainCNF.variable_sites _ _).le.trans (prepared_occurrences G x)
  have clauses (f:Fin (prepared G).length) : Fintype.card {j:Site G // j.1=f}≤3 :=
    (MainCNF.clause_sites _ _).le.trans (prepared_width G _ (List.getElem_mem ..))
  obtain ⟨h,P,capacity,small,_⟩ := scope_packing (T := T) (MainCNF.coord (prepared G)) r 3 3
    (by decide) varCount clauses space bins
  refine ⟨h,P,small,fun t => dimension_budget _ _ p positive (by decide : 0<3) P capacity sizes.2 tail t,?_⟩
  exact P.reconstruct lo k q nodes inj nz _ _ ((Nat.mul_le_mul_right k (MainCNF.cloned_degree (three G))).trans_lt jets)

end Paper7.MainSparse

#print axioms Paper7.MainCNF.variable_sites
#print axioms Paper7.MainSparse.real_scan
