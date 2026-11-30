import Paper7.NormalBarrierSparseBudgetParser
import Paper7.NativeDfsFileCallSpace

noncomputable section
namespace Paper7.NormalBarrier.SparseBudget
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open LowWeight LowWeight.Physical QuadraticVerifier.BackdoorCount NativeDfsControl
open CapacityPatternsFinite (volume)

def cost (C:Circuit (Fin w)) (t:ℕ):=w+(source C t).length

theorem original:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀{w} (C:Circuit (Fin w)) (t:ℕ),
    let d:=SparsePhysical.radius w t;let W:=K*(cost C t+1)^e
    ∃s,s≤volume w d*W ∧ FileCall.Returns D o (Fields.word (source C t)) (Fields.word [SparsePhysical.ball C d]) s W:=by
  obtain ⟨P,a,f,A,i,prep,correct⟩:=parser
  obtain ⟨Q,b,B,j,run_⟩:=SparsePhysical.radius_input
  let first_:=call CountCompiler.Listings.machine CountCompiler.Listings.out P
  let port:=Preparation.slot CountCompiler.Listings.out a
  let fee:=fun n:ℕ=>100*(n+2)^2+1+A*(n+2)^i+1+B*(n+1)^j
  have poly:PolyBound fee:=by
    dsimp only [fee];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,price⟩:=poly
  refine ⟨call first_ port Q,Preparation.slot port b,K,e,?_⟩;intro w C t
  let d:=SparsePhysical.radius w t;let n:=cost C t;let x:=Fields.word (source C t);let y:=Fields.word (listed C t)
  let z:=Fields.word (Raw.bare C d);let out:=Fields.word [SparsePhysical.ball C d];let V:=volume w d
  have xl:x.1+w+2=n+2:=by change (source C t).length+w+2=w+(source C t).length+2;omega
  have yl:y.1+1=n+2:=by
    change (listed C t).length+1=w+(source C t).length+2
    simp only [source,listed,ExplicitFile.word,List.length_append,ResidueSegments.unary_length];omega
  have saved:Decoder.At first_ port x z (100*(n+2)^2+1+A*(n+2)^i):=by
    have first:=name_file C (bits t);have next:=prep y
    rw [correct] at next
    change Decoder.At P a y z (A*(y.1+1)^i) at next
    rw [yl] at next
    have actual:=Decoder.thenAt first next
    change Decoder.At first_ port x z (100*(x.1+w+2)^2+1+A*(n+2)^i) at actual
    rwa [xl] at actual
  obtain ⟨s,sp,stop,origin,stdout⟩:=saved
  have ready:=FileCall.from_clock first_ port x z s ⟨stop,origin,stdout⟩
  obtain ⟨u,up,done_⟩:=run_ C d (min_le_left ..)
  have n0:Raw.cost C≤n:=by change w+(Code.write C).length≤w+(Code.write C++bits t).length;simp
  have room:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.succ_le_succ n0) j)
  have end_:=Branches.State.wider room done_
  obtain ⟨r,steps,file_⟩:=FileCall.executed first_ port Q b x z out s u s (B*(n+1)^j) ready end_
  have W:fee n≤K*(n+1)^e:=price n
  have fit:max s (B*(n+1)^j)≤K*(n+1)^e:=by apply le_trans _ W;dsimp [fee];omega
  have vp:0<V:=(positive w d).trans_eq (visits w d)
  have pre:s+1≤100*(n+2)^2+1+A*(n+2)^i+1:=by omega
  have vpre:s+1≤V*(100*(n+2)^2+1+A*(n+2)^i+1):=pre.trans (Nat.le_mul_of_pos_left _ vp)
  have time_:u≤V*(B*(n+1)^j):=up.trans (Nat.mul_le_mul_left _ room)
  refine ⟨r,steps.trans (?_ : s+1+u≤V*(K*(n+1)^e)),Branches.State.wider fit file_⟩
  apply le_trans _ (Nat.mul_le_mul_left V W)
  dsimp [fee];rw [Nat.mul_add];omega

theorem promised (C:Circuit (Fin w)) (t:ℕ) (h:SparsePhysical.promise C t):
    SparsePhysical.ball C (SparsePhysical.radius w t)=true ↔ ∃x:Fin w→Bool,C.eval x=true:=SparsePhysical.complete_ C t h

end Paper7.NormalBarrier.SparseBudget
#print axioms Paper7.NormalBarrier.SparseBudget.original

