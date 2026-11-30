import Paper7.NormalBarrierLowWeightRawParser
import Paper7.AlgebraPermissionExposedPairFilter
import Paper7.CircuitFeedbackReplayAdapter

noncomputable section
namespace Paper7.NormalBarrier.LowWeight.Physical.Raw
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def request (C:Circuit (Fin w)) (d:ℕ):Input:=
  let v:=params C d
  Fields.word (Relay.binary (BlockEntry.request ((NativeDfsReplayExport.Request.base 3).eval v)
    ((NativeDfsReplayExport.Request.number 3).eval v) (false::false::sourceFile C)))

theorem printer:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀{w:ℕ} (C:Circuit (Fin w)) (d:ℕ),d≤w→
    let U:=A*(cost C+1)^e
    (∀j,params C d j≤U) ∧ Decoder.At D o (Fields.word (bare C d)) (request C d) U:=by
  obtain ⟨P,a,f,A,i,first_,toMid⟩:=parsed
  obtain ⟨Q,b,g,B,j,second,toRequest⟩:=NativeDfsReplayExport.Request.framed_printed (by decide:3≤252) [false,false] (Term.var 0)
  obtain ⟨K,h,two⟩:=PermissionExposedPairFilter.compose_poly first_ second
  let D:=call P a Q;let o:=slot a b;let sz:=fun n:ℕ=>4*(n+1)
  let price:=fun n=>sz n+(100*(sz n)^2+1+K*(sz n)^h)
  have budget:PolyBound price:=by
    dsimp only [price,sz];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨H,e,limit⟩:=budget
  refine ⟨call CountCompiler.Listings.machine CountCompiler.Listings.out D,slot CountCompiler.Listings.out o,H,e,?_⟩
  intro w C d small
  let x:=Fields.word (bare C d);let y:=Fields.word (named C d);let v:=params C d;let n:=cost C
  obtain ⟨sx,sy,ss,sw,sd⟩:=bounded C d small
  have work:=two y
  have computed:(g∘f) y=request C d:=by
    change g (f (Fields.word (named C d)))=_
    rw [toMid C d small];exact toRequest v (sourceFile C) rfl
  rw [computed] at work
  obtain ⟨t,clock,stop,home,stdout⟩:=Decoder.thenAt (listing C d) work
  have bound:=limit n
  have room:sz n≤H*(n+1)^e:=(Nat.le_add_right _ _).trans bound
  have fields:∀j,params C d j≤sz n:=by intro j;fin_cases j <;> first|exact ss|exact sw|exact sd
  have ar:=Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left sx 2)
  have br:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left sy h)
  refine ⟨fun j=>(fields j).trans room,t,?_,stop,home,stdout⟩
  apply clock.trans;apply le_trans _ bound
  change 100*((bare C d).length+w+2)^2+1+K*((named C d).length+1)^h≤sz n+(100*(sz n)^2+1+K*(sz n)^h)
  change _≤100*(sz n)^2 at ar;change _≤K*(sz n)^h at br;omega

end Paper7.NormalBarrier.LowWeight.Physical.Raw
#print axioms Paper7.NormalBarrier.LowWeight.Physical.Raw.printer

