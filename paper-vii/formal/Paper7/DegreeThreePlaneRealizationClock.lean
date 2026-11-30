import Paper7.DegreeThreePlaneRealizationOuter
import Paper7.DegreeThreePlaneAddressInitial

/-! The labels stored by the true growing graph carry their exact
chronological positions in the geometric left and right banks. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross
open scoped Classical
variable {p:Address.Input}
abbrev Time (p:Address.Input):=Fin (3*p.m)
def clock (p:Address.Input) (t:Address.A p):Time p:=t.cast (Nat.mul_comm ..)
def oldTime (p:Address.Input) (t:ℕ) (j:Fin (Address.labels p t).length):Time p:=
  clock p (Address.rank p (Address.idAt p t j))
theorem label_clock (p:Address.Input) (t:Address.A p):OuterSkeleton.label p.T (clock p t)=Occurrence.item p.T (Address.order p t):=by
  have bound:t.val<(Occurrence.route p.T).reverse.length:=by rw [List.length_reverse,Occurrence.length_];exact (clock p t).isLt
  have e:=List.getElem_of_eq (Address.route_eq p) (i:=t.val) bound
  change (Occurrence.route p.T).reverse[t.val]=_
  exact e.trans (by simp [Address.ordered])
theorem occurrence_clock (p:Address.Input) (t:Address.A p):OuterSkeleton.occurrence p.T (clock p t)=finProdFinEquiv.symm (Address.order p t):=by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply,OuterSkeleton.occurrence,Equiv.apply_symm_apply]
  apply Fin.ext
  change Occurrence.address (OuterSkeleton.label p.T (clock p t))=(Address.order p t).val
  rw [label_clock,Occurrence.item_address]
theorem owner_clock (p:Address.Input) (t:Address.A p):OuterSkeleton.owner p.T (clock p t)=Compiler.owner p (Address.order p t):=by
  unfold OuterSkeleton.owner Compiler.owner;rw [occurrence_clock]
theorem time_before (p:Address.Input) (t:ℕ) (j:Fin (Address.labels p t).length):(oldTime p t j).val<t:=
  (Address.mem_old ..).mp (Address.id_mem ..)
theorem old_time_label (p:Address.Input) (t:ℕ) (j:Fin (Address.labels p t).length):
    OuterSkeleton.label p.T (oldTime p t j)=(Address.labels p t)[j]:=by
  rw [oldTime,label_clock,Address.order_rank,Address.label_at]
theorem old_time_inj (p:Address.Input) (t:ℕ):Function.Injective (oldTime p t):=by
  intro a b eq;apply Address.id_inj;apply Address.rank_inj;apply Fin.ext
  exact congrArg (Fin.val : Time p→ℕ) eq
theorem occurrence_inj (p:Address.Input):Function.Injective (OuterSkeleton.occurrence p.T):=by
  intro a b eq;apply OuterSkeleton.dest_injective;apply Fin.ext
  have same:=congrArg (fun z:Fin p.m×Fin 3=>(finProdFinEquiv z).val) eq
  simpa only [OuterSkeleton.occurrence,Equiv.apply_symm_apply,Fin.coe_cast] using same
def clause (p:Address.Input) (i:Time p):Base.Label p.n p.m:=.inr (OuterSkeleton.occurrence p.T i)
theorem clause_inj (p:Address.Input):Function.Injective (clause p):=fun _ _ h=>occurrence_inj p (Sum.inr.inj h)
theorem clock_left (p:Address.Input) (t:Address.A p):(Occurrence.item p.T (Address.order p t)).val.1=
    .inl (OuterSkeleton.owner p.T (clock p t)):=by rw [owner_clock];rfl
theorem clock_right (p:Address.Input) (t:Address.A p):(Occurrence.item p.T (Address.order p t)).val.2=clause p (clock p t):=by
  rw [clause,occurrence_clock];rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.old_time_label
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.occurrence_inj

