import CompactLocalCount
import NativeModeSourceCountABI

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open Paper7
open NativeIncidenceEnvelope (Query)
open scoped BigOperators

def live (a : Query) (i : Fin a.rows.length) (v : Fin a.n) : Prop :=
  ∃ t∈a.rows.get i,v∈t

abbrev Incidence (a : Query) :=
  {u : Fin a.rows.length × Fin a.n // live a u.1 u.2}

noncomputable instance (a : Query) : Fintype (Incidence a) := Fintype.ofFinite _

def owner {a : Query} (u : Incidence a) := u.val.1
def variableEnd {a : Query} (u : Incidence a) := u.val.2

def asIncidence (a : Query) (i : Fin a.rows.length)
    (t : {t // t∈a.rows.get i}) (v : {v // v∈t.val}) : Incidence a :=
  ⟨(i,v.val),⟨t.val,t.property,v.property⟩⟩

def liftTerm (a : Query) (i : Fin a.rows.length) (t : {t // t∈a.rows.get i}) :
    Finset (Incidence a) := by
  classical
  exact t.val.attach.image (asIncidence a i t)

def liftRow (a : Query) (i : Fin a.rows.length) :=
  (a.rows.get i).attach.map (liftTerm a i)

theorem lifted_card (a : Query) (i : Fin a.rows.length) (t : {t // t∈a.rows.get i}) :
    (liftTerm a i t).card≤t.val.card := by
  classical
  unfold liftTerm
  exact Finset.card_image_le.trans_eq Finset.card_attach

theorem lifted_own (a : Query) (i : Fin a.rows.length)
    (t : {t // t∈a.rows.get i}) (u : Incidence a)
    (h : u∈liftTerm a i t) : owner u=i := by
  classical
  unfold liftTerm at h
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
  rfl

theorem lifted_subset (a : Query) (i : Fin a.rows.length)
    (t : {t // t∈a.rows.get i}) (A : Finset (Fin a.n)) :
    liftTerm a i t ⊆ incidencePoint variableEnd A ↔ t.val⊆A := by
  classical
  constructor
  · intro h v hv
    let e := asIncidence a i t ⟨v,hv⟩
    have m : e∈liftTerm a i t := Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_attach _ _,rfl⟩
    simpa [incidencePoint,e,asIncidence,variableEnd] using h m
  · intro h u hu
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
    simpa [incidencePoint,asIncidence,variableEnd] using h v.property

/-- Replacing each source variable occurrence by its literal (row,var)
incidence does not change the value of any normalized parity row. -/
theorem lifted_row_value (a : Query) (i : Fin a.rows.length) (A : Finset (Fin a.n)) :
    localValue variableEnd (liftRow a i) A = monomialCount (a.rows.get i) A := by
  classical
  unfold localValue liftRow monomialCount
  rw [List.filter_map]
  conv_rhs => rw [←List.attach_map_subtype_val (a.rows.get i),List.filter_map]
  simp only [List.length_map]
  apply congrArg (fun xs : List {t // t∈a.rows.get i} => (xs.length : Int))
  apply List.filter_congr
  intro t _
  simp only [Function.comp_apply,decide_eq_decide]
  exact lifted_subset a i t A

theorem true_source_value (a : Query) :
    countEven (fun (A : Finset (Fin a.n)) (i : Fin a.rows.length)=>
      localValue variableEnd (liftRow a i) A) = sourceCount a := by
  unfold sourceCount
  congr 1
  funext A i
  exact lifted_row_value a i A

theorem lifted_scopes (a : Query) (k : Nat)
    (h : ∀ i : Fin a.rows.length,∀ t∈a.rows.get i,t.card≤k) :
    ∀ i : Fin a.rows.length,∀ S∈liftRow a i,S.card≤k := by
  intro i s hs
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs
  exact (lifted_card a i t).trans (h i t.val t.property)

theorem source_own (a : Query) :
    ∀ i : Fin a.rows.length,∀ S∈liftRow a i,∀ u∈S,owner u=i := by
  intro i s hs u hu
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs
  exact lifted_own a i t u hu

/-- Exact source-level endpoint over real incidence supports and retained
mathematical n. This is the target of the native mode transport, not
the claimed time or space theorem for producing that support sum. -/
theorem source_count_grouped {G H : Type}
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (a : Query) (testGroup : Fin a.rows.length→G) (variableGroup : Fin a.n→H)
    (d k p : Nat) (retained : a.n≤d) (hp : d+1≤p)
    (arity_limit : ∀ i : Fin a.rows.length,∀ t∈a.rows.get i,t.card≤k) :
    let K := k*(a.rows.length+2*d)
    (reduceCoeff hp (coeffSum p (d+1)
      (∑ S ∈ (Finset.univ : Finset (Incidence a)).powerset.filter (fun t=>t.card≤K),
        (∏ g, ∏ i ∈ blockSupport testGroup Finset.univ g,
          MainDifferences.diff (blockSupport owner S i)
            (fun T=>trackJet p d (monomialCount (liftRow a i) T : Int))) *
        (∏ h, (2 : Jet p (d+1))^((blockSupport variableGroup Finset.univ h).card -
          (blockSupport variableGroup (S.image variableEnd) h).card))))).val =
      sourceCount a := by
  classical
  have H : Fintype.card (Fin a.n)≤d := by simpa using retained
  simpa only [Fintype.card_fin,true_source_value] using
    compact_local_count (liftRow a) owner variableEnd testGroup variableGroup
      d k p H hp (lifted_scopes a k arity_limit) (source_own a)

#print axioms source_count_grouped
#print axioms true_source_value
#print axioms lifted_scopes
#print axioms source_own
#print axioms lifted_card
#print axioms lifted_own
#print axioms lifted_subset
#print axioms lifted_row_value
end SharpETH.Compact.NativeSourceCount




