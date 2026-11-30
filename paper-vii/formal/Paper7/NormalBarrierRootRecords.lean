import Paper7.NormalBarrierExposedCount
import Paper7.NormalBarrierPhysicalContext
import Paper7.NormalBarrierLocalRecords

/-! The once-subdivided ordinary root retains the honest edge
assignment and the one private unit sign per original variable.
Complete nonzero marginal lists have the same fixed-cut lower bound
at every working precision admitting a low-bit reduction. -/

noncomputable section
namespace Paper7.NormalBarrier.PinnedHost
open DNNF Crossing Records OwnerCut ExposedSupport NativeNetwork SubdivisionSpin Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I:Type} [Fintype I] [LinearOrder I] (G:Graph I) (R:Type) [CommRing R]

abbrev root (z:I→Bool) := SourceHost.subdivide (own G) (table G R z)

def rootGeometry : Geometry (Wire G×Bool) (Site G⊕Wire G) I where
  first q := Sum.inl (own G q)
  last q := Sum.inr q.1
  owner i := Sum.inl (Sum.inr (Sum.inl i))

def rootValue (v:Site G⊕Wire G) (z:I→Bool) (x:Wire G×Bool→Bool) : R := match v with
  | .inl v => (root G R z).lval v x
  | .inr w => (root G R z).rval w x

theorem root_private : Private (rootGeometry G) (rootValue G R) := by
  rintro (v|w) z z' x x' hi he
  · have edges := (root G R z').llocal v x x' (fun e h=>he e (Or.inl (congrArg Sum.inl h)))
    apply Eq.trans _ edges
    rcases v with i|i|e
    · rfl
    · have same:=hi i rfl
      have tab : table G R z (.inr (.inl i))=table G R z' (.inr (.inl i)) := by
        funext u; by_cases h:u (unitCopy G i)=z' i <;> simp [table,condition,same,h]
      exact congrFun tab _
    · rfl
  · exact (root G R z).rlocal w x x' (fun e h=>he e (Or.inr (congrArg Sum.inr h)))

variable (ψ:R→+*ZMod 2) (z:I→Bool)

def rootAssignments : surviving ψ (root G R z) ≃ {x:Wire G→Bool // ψ (oldFactors (own G) (table G R z) x)≠0} := by
  let W:=Wire G
  let e:=pairAssignment W
  let P (b:(W→Bool)×(W→Bool)) := ψ (term (root G R z) (e b))≠0
  let eq : surviving ψ (root G R z) ≃ {b // P b} :=
    Equiv.subtypeEquiv e.symm (fun x=>by change _ ↔ ψ (term (root G R z) (e (e.symm x)))≠0; rw [Equiv.apply_symm_apply])
  apply eq.trans (graphFiber id P _ _)
  intro x y
  have both : term (root G R z) (e (x,y))=
      (∏v,table G R z v (fun q=>e (x,y) q.val))*(if x=y then 1 else 0) := by
    change (∏v,table G R z v (fun q=>e (x,y) q.val))*
      (∏w,if e (x,y) (w,false)=e (x,y) (w,true) then 1 else 0)=_
    congr 1
    simpa only [e,pairAssignment,Equiv.coe_fn_mk,Bool.false_eq_true,ite_false,ite_true] using (allEqual (R:=R) x y)
  have same : e (y,y)=fun u=>y u.1 := by funext u; simp [e,pairAssignment]
  simp only [P,both,id_eq]
  by_cases h:x=y
  · subst x; simp [same,oldFactors]
  · simp [h]

theorem original_count : naturalCount ψ (root G R z)=if G.pos z then 1 else 0 :=
  (natural_card ψ _).trans ((Fintype.card_congr (rootAssignments G R ψ z)).trans (hard_card ψ G z))

abbrev rootTable := portTable (rootGeometry G) (rootValue G R)
abbrev rootLift := portTable (rootGeometry G) (fun v z x=>bitLift ψ (rootValue G R v z x))

set_option maxHeartbeats 1300000 in
theorem root_identity : contract (rootGeometry G) (fun _=>Bool) (rootLift G R ψ) z=if G.pos z then 1 else 0 := by
  rw [port_contraction]
  · have p (x:Wire G×Bool→Bool) :
        (∏v:(Site G⊕Wire G),bitLift ψ (rootValue G R v z x))=
          (∏v:Site G,bitLift ψ ((root G R z).lval v x))*∏w:Wire G,bitLift ψ ((root G R z).rval w x) :=
        Fintype.prod_sum_type (fun v=>bitLift ψ (rootValue G R v z x))
    simp only [p]
    have calcCount:=original_count G R ψ z
    unfold naturalCount at calcCount
    convert calcCount using 1
    congr 3
    exact Subsingleton.elim _ _
  · intro v w w' x x' hi he; exact congrArg (bitLift ψ) (root_private G R v w w' x x' hi he)

variable (cut:(Site G⊕Wire G)→Bool)

include ψ in
theorem root_matched (M:Matching G (originals (rootGeometry G) cut)) :
    let N:=rootGeometry G
    let F:=rootTable G R
    (4/3:ℝ)^M.edges.card≤
      (∑x,mu (1/3) x*(active (fun j x=>leftRecord N cut (fun _=>Bool) M F j x≠0) x:ℝ))*
      (∑y,mu (1/3) y*(active (fun j y=>rightRecord N cut (fun _=>Bool) M F j y≠0) y:ℝ)) :=
  ring_lists (rootGeometry G) cut _ M ψ (rootTable G R) (rootLift G R ψ)
    (fun _ _ _=>(lift_residue ψ _).symm) (root_identity G R ψ)

end Paper7.NormalBarrier.PinnedHost

#print axioms Paper7.NormalBarrier.PinnedHost.original_count
#print axioms Paper7.NormalBarrier.PinnedHost.root_matched
