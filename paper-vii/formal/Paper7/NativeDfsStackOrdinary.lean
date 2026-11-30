import Paper7.NativeDfsStackPath
import Paper7.NativeDfsFileForward
/-! A single ordinary computation executes each node transition of
the finite evaluation, always reusing the same physical call origin.
The caller passes only the original root frame, with no preloaded
stack, iteration clock, or work bound. -/
noncomputable section
namespace Paper7.NativeDfsControl.StackFile
open Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem ordinary (D:Decider) (o:Fin D.k):∃Z:Decider,∃z:Fin Z.k,∃A e:ℕ,∀{takes:Word→Event→Prop} {c y:Word}
    (ev:Evaluation takes c y) (M T W:ℕ),y.length≤M→
    (∀r∈ev.events [],(current r.caller r.prior).length≤M ∧ r.event.code.length≤M)→
    (∀r∈ev.events [],takes r.caller r.event→∃u≤T,FileCall.Returns D o (Fields.word r.caller) (Fields.word r.event.code) u W)→
    let P:=A*(M+1)^e
    ∃u≤(ev.calls+1)*(P+28*T),FileCall.Returns Z z (Fields.word c) (Fields.word y) u (P+16*W):=by
  obtain ⟨F,f,B,k,one⟩:=frame D o
  obtain ⟨Q,q,H,h,loop⟩:=Exchange.Controller.bounded F f
  have ini:Prints id (fun a:Word=>pair a []):=(copy (id:Word→Word)).both (constant id [])
  obtain ⟨Z,z,J,l,load⟩:=forward ini Q q
  have poly_:PolyBound (fun n=>J*(n+1)^l+1+H*(n+1)^h+116*(n+1)+28*(B*(2*n+1)^k)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,poly⟩:=poly_;refine ⟨Z,z,A,e,?_⟩
  intro takes c y ev M T W last sizes act
  let rs:=ev.events [];let n:=rs.length;let x:=payloadAt rs y;let P:=A*(M+1)^e;let size_:=B*(2*M+1)^k
  have path:Path takes (current c []) rs (true::y):=ev.routed []
  have first:x 0=pair c []:=congrArg List.tail (first_word path)
  have end_:x n=y:=congrArg List.tail (last_word rs (true::y))
  have len:n=ev.calls:=ev.length_ []
  have pos:0<n:=by cases ev <;> exact Nat.zero_lt_succ _
  have caps:∀j≤n,(x j).length≤M:=fun j hj=>max_payload path j M hj last (fun r hr=>(sizes r hr).1)
  have steps (j:ℕ) (hj:j<n):∃u≤size_+T,FileCall.Returns F f (Fields.word (false::x j)) (Fields.word (decide (j+1=n)::x (j+1))) u (size_+W):=by
    obtain ⟨r,hr,allowed,src,dst⟩:=rowAt path j hj
    obtain ⟨u,hu,real⟩:=act r hr allowed
    obtain ⟨v,hv,ret⟩:=one r u W real
    have sm:=sizes r hr
    have m:B*((current r.caller r.prior).length+r.event.code.length+1)^k≤size_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have p0:=tagged path j hj.le;rw [decide_eq_false (Nat.ne_of_lt hj)] at p0
    have p1:=tagged path (j+1) hj
    rw [←p0,←p1,src,dst]
    exact ⟨v,by change v≤B*((current r.caller r.prior).length+r.event.code.length+1)^k+u at hv;omega,space_mono ret (Nat.add_le_add_right m W)⟩
  obtain ⟨v,hv,ret⟩:=loop n x M (size_+T) (size_+W) pos caps steps
  rw [first,end_] at ret
  obtain ⟨u,hu,final⟩:=load c _ v _ ret
  have cap0:=caps 0 (Nat.zero_le n);rw [first,NativeDfsLeaf.Product.pair_size] at cap0
  have cc:c.length≤M:=by omega
  have cs:J*(c.length+1)^l≤J*(M+1)^l:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right cc 1) _)
  have paid:J*(M+1)^l+1+H*(M+1)^h+116*(M+1)+28*size_≤P:=poly M
  have link:116*(M+1)+28*(size_+T)≤P+28*T:=by omega
  have mul:=Nat.mul_le_mul_left n link
  change u≤J*(c.length+1)^l+1+v at hu
  change v≤H*(M+1)^h+n*(116*(M+1)+28*(size_+T)) at hv
  refine ⟨u,?_,space_mono final ?_⟩
  · change u≤(ev.calls+1)*(P+28*T);rw [←len,Nat.add_mul,Nat.one_mul];omega
  · change max (J*(c.length+1)^l) (H*(M+1)^h+16*(size_+W))≤P+16*W;omega
end Paper7.NativeDfsControl.StackFile
#print axioms Paper7.NativeDfsControl.StackFile.ordinary
