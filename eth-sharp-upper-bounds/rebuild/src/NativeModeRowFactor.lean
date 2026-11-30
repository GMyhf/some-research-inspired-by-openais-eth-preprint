import NativeModeSourceIncidence
import NativeModeDiffMap
import NativeDescriptorSemantics

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open Paper7 NativeIncidenceEnvelope NativeDescriptorMonomials

def row (q : Query) (i : Fin q.rows.length) : Row := ⟨q.n,q.rows.get i⟩

def scopeIncidence (q : Query) (i : Fin q.rows.length) :
    (keepScope (row q i)).small ↪ Incidence q where
  toFun j :=
    ⟨(i,(keepScope (row q i)).embed j),by
      obtain ⟨t,ht,hj⟩ := sought_variable_used (row q i) j
      exact ⟨t,ht,hj⟩⟩
  inj' := by
    intro j l h
    apply (keepScope (row q i)).embed.injective
    exact congrArg (fun z : Incidence q=>z.val.2) h

theorem same_row_incidence {q : Query} {a b : Incidence q}
    (hi : owner a=owner b) (hv : variableEnd a=variableEnd b) : a=b :=
  Subtype.ext (Prod.ext hi hv)

theorem scope_incidence_variables (q : Query) (i : Fin q.rows.length)
    (B : Finset (keepScope (row q i)).small) :
    (B.map (scopeIncidence q i)).image variableEnd = B.map (keepScope (row q i)).embed := by
  ext v
  constructor
  · intro h
    obtain ⟨u,hu,hv⟩ := Finset.mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_map.mpr ⟨j,hj,hv⟩
  · intro h
    obtain ⟨j,hj,hv⟩ := Finset.mem_map.mp h
    exact Finset.mem_image.mpr ⟨scopeIncidence q i j,Finset.mem_map.mpr ⟨j,hj,rfl⟩,hv⟩

theorem same_row_subset (q : Query) (i : Fin q.rows.length)
    (t : {t // t∈q.rows.get i}) (A : Finset (Incidence q))
    (scope : ∀ x∈A,owner x=i) :
    liftTerm q i t ⊆ A ↔ t.val⊆A.image variableEnd := by
  constructor
  · intro h v hv
    let u := asIncidence q i t ⟨v,hv⟩
    have hu : u∈liftTerm q i t := by
      unfold liftTerm
      exact Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_attach _ _,rfl⟩
    exact Finset.mem_image.mpr ⟨u,h hu,rfl⟩
  · intro h u hu
    unfold liftTerm at hu
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,hv⟩ := Finset.mem_image.mp (h v.property)
    have same : asIncidence q i t v=y :=
      same_row_incidence (scope y hy).symm hv.symm
    rw [same]
    exact hy

theorem lifted_row_actual (q : Query) (i : Fin q.rows.length)
    (A : Finset (Incidence q)) (scope : ∀ x∈A,owner x=i) :
    monomialCount (liftRow q i) A = monomialCount (q.rows.get i) (A.image variableEnd) := by
  classical
  unfold liftRow monomialCount
  rw [List.filter_map]
  conv_rhs => rw [←List.attach_map_subtype_val (q.rows.get i),List.filter_map]
  simp only [List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro t _
  simp only [Function.comp_apply,decide_eq_decide]
  exact same_row_subset q i t A scope

/-- A real compressed local native row coefficient equals the signed
source incidence factor on the same selected variables. Both size and
sign of the Möbius subsets are transported exactly. -/
theorem physical_row_factor (q : Query) (i : Fin q.rows.length)
    (A : Finset (keepScope (row q i)).small) (p d : Nat) :
    MainDifferences.diff A (fun B=>
      trackJet p d (monomialCount ((row q i).ts.map (keepScope (row q i)).compact) B : Int)) =
    MainDifferences.diff (A.map (scopeIncidence q i)) (fun T=>
      trackJet p d (monomialCount (liftRow q i) T : Int)) := by
  rw [jet_factor]
  rw [←diff_map (scopeIncidence q i)]
  apply congrArg (MainDifferences.diff A)
  funext B
  have scope : ∀ x∈B.map (scopeIncidence q i),owner x=i := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    rfl
  rw [lifted_row_actual q i _ scope,scope_incidence_variables]
  rfl

theorem scope_covers_row (q : Query) (i : Fin q.rows.length) (u : Incidence q)
    (his : owner u=i) : ∃ j,scopeIncidence q i j=u := by
  have mem : u.val.2∈scope (row q i).ts := by
    have h := u.property
    change u.val.1=i at his
    rw [his] at h
    exact (scope_mem (row q i).ts u.val.2).mpr h
  have kept : (keepScope (row q i)).keep u.val.2=true := decide_eq_true mem
  let j := NativePhysicalSlots.ordinal (keepScope (row q i)).keep u.val.2 kept
  refine ⟨j,same_row_incidence his.symm ?_⟩
  exact NativePhysicalSlots.occupied_ordinal _ _ _

/-- Only the exact concrete bit-at-incidence identity remains to connect
the measured decoder to this source subset: no support-cardinality
hypothesis is substituted for the real bit association. -/
theorem selected_row_exact (q : Query) (i : Fin q.rows.length)
    (A : Finset (keepScope (row q i)).small) (S : Finset (Incidence q))
    (agree : ∀ j,j∈A ↔ scopeIncidence q i j∈S) :
    A.map (scopeIncidence q i)=blockSupport owner S i := by
  ext u
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
    exact (mem_blockSupport ..).mpr ⟨(agree j).mp hj,rfl⟩
  · intro h
    obtain ⟨hs,ho⟩ := (mem_blockSupport ..).mp h
    obtain ⟨j,rfl⟩ := scope_covers_row q i u ho
    exact Finset.mem_map.mpr ⟨j,(agree j).mpr hs,rfl⟩

#print axioms scope_covers_row
#print axioms selected_row_exact
#print axioms scope_incidence_variables
#print axioms same_row_subset
#print axioms lifted_row_actual
#print axioms physical_row_factor
end SharpETH.Compact.NativeSourceCount
