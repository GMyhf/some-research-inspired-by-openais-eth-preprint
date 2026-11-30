import Paper7.QuadraticVerifierPhysicalGateMachines
import Paper7.QuadraticVerifierPhysicalOriginalFile

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation
open Relay

def Source.reduction (s : Source w g):=reduce s.dimension s.rows
def Source.rank (s : Source w g):=degreeRank s.reduction

theorem dimensions_budget (s : Source w g):s.dimension+s.rows.length≤s.budget:=by
  have t:=SelectedIndex.count_le s.cut
  have sz:=(structure_ s.program s.output s.cut).2.2.2
  change s.spelling.length=_ at sz
  have large:g≤g*(6+2*CircuitEncoding.Code.width w g):=Nat.le_mul_of_pos_right _ (by omega)
  rw [s.rows_size];unfold Source.dimension Source.budget;rw [sz];unfold bytes;omega

theorem mono_fee (f : Fee) (i j : ℕ) (h : i≤j):f.eval i≤f.eval j:=by
  induction f with
  | fixed a=>exact le_rfl
  | input=>exact h
  | add a b x y=>exact Nat.add_le_add x y
  | mul a b x y=>exact Nat.mul_le_mul x y

def RawCounted (P : OutputMachine) (F : Family 2) (o : Output):Prop:=
  ∃K e : ℕ,∀{w g : ℕ}(s : Source w g),let a:=s.reduction;let d:=residual a;let W:=K*(s.budget+1)^e
    ∃t,t≤2^s.rank*W ∧
      Loader.Answer (Chain.machine F P.device.machine P.out) (Chain.boot F P.out (P.device.initial (Fields.word s.spelling)))
        (Chain.output F P.device.k) 0 t W (o.address d.1 d.2.length) (o.length d.1 d.2.length) (o.bits d.1 d.2.length (zeroSet s.rows).card)

theorem count_raw (P : OutputMachine) (produce : InputBounded P) (F : Family 2) (o : Output) (stream : Solves F o):
    RawCounted P F o:=by
  obtain ⟨A,e,generate⟩:=produce;obtain ⟨B,f,count_⟩:=stream
  obtain ⟨K,e',bound⟩:=(Charges.total A e B f).polynomial
  refine ⟨K,e',?_⟩;intro w g s
  let n:=s.dimension;let qs:=s.rows;let a:=reduce n qs;let ds:=residual a;let xs:=exchange (Tape.summary a);let N:=s.budget
  let r:=degreeRank a;let c:=Loader.cost xs;let space_:=B*(ds.1+ds.2.length+1)^f
  let dst:=o.address ds.1 ds.2.length;let l:=o.length ds.1 ds.2.length;let b:=o.bits ds.1 ds.2.length (zeroSet qs).card
  obtain ⟨dim,rank_,data,exact_⟩:=source qs a
  obtain ⟨dmax,rmax,masks,_⟩:=size_bounds qs a
  obtain ⟨p,charge,stopped,at0,file⟩:=generate s
  obtain ⟨u,time,space⟩:=count_ ds.1 ds.2
  have feed:Loader.requested xs=parameters ds.1 ds.2.length:=by rw [Loader.requested,dim,rank_]
  have core:Walsh.Stream.CountRun F (Loader.requested xs) (NativeBinary.memory (payload xs)) u space_ dst l b:=by
    rw [feed,data];unfold b;rw [←exact_];exact space
  let C:=P.device.initial (Fields.word s.spelling)
  obtain ⟨t,done_,actual⟩:=Chain.physical F P.device.machine C P.out xs p u space_ dst l b (fun _=>rfl) stopped at0 file core
  have cap:n+qs.length≤N:=dimensions_budget s
  have nextN:ds.1+ds.2.length+1≤(N+1)+1:=by change ds.1≤n at dmax;change ds.2.length≤qs.length+1 at rmax;omega
  have mem:space_≤B*((N+1)+1)^f:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nextN f)
  have ut:u≤2^r*(2*(B*((N+1)+1)^f)):=by
    have h:=Nat.mul_le_mul masks mem
    change 2^ds.2.length*space_≤(2*(2^r))*(B*((N+1)+1)^f) at h
    calc
      u≤2^ds.2.length*space_:=time
      _≤(2*(2^r))*(B*((N+1)+1)^f):=h
      _=2^r*(2*(B*((N+1)+1)^f)):=by ac_rfl
  have price:= (Charges.extent_fit qs a).trans (mono_fee Charges.relay _ _ cap)
  obtain ⟨clock,allSpace⟩:=Charges.work A e B f N p c u t space_ r (by positivity) charge price ut mem done_
  exact ⟨t,clock.trans (Nat.mul_le_mul_left _ (bound N)),wider _ _ _ _ _ _ _ _ _ _ (allSpace.trans (bound N)) actual⟩

theorem Source.rank_le (s : Source w g):s.rank≤SelectedIndex.count s.cut+1:=by
  unfold Source.rank
  rw [←s.rows_size]
  cases s.reduction with
  | inconsistent _=>exact Nat.zero_le _
  | reduced _ _ _ _ _ _ len _ _ _=>exact len

noncomputable def Source.accepting (s : Source w g):=Nat.card {x : Fin w→Bool // s.program.run (TruthCNF.Gate.value x) s.output=true}
theorem original_count (s : Source w g) (h : SelectedCount.Quadratic s.program s.output s.cut):
    (zeroSet s.rows).card=s.accepting:=by
  have card:=Nat.card_congr ((SelectedCount.solutionEquiv s.program s.output s.cut h).trans (Selected.solutionEquiv s.program s.output s.cut))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at card;exact card

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.count_raw
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.original_count
