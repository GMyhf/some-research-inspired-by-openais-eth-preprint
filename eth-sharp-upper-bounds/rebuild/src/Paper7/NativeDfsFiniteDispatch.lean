import Paper7.NativeDfsFileForward
import Paper7.NativeDfsFileOperations
import Paper7.NativeDfsBranchExecution
/-! A finite table of ordinary routines is selected by physically
consuming a self-delimiting unary tag. A costly unselected routine
takes no steps. The selected call retains its original time and its
fixed physical space interval, plus one polynomial parsing budget. -/
namespace Paper7.NativeDfsControl.Routines
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Routine where
  device:Decider
  out:Fin device.k

def Routine.takes (r:Routine) (x y:Word) (t W:ℕ):Prop:=
  FileCall.Returns r.device r.out (Fields.word x) (Fields.word y) t W

theorem marked (l r:Routine):∃z:Routine,∃A e:ℕ,∀(b:Bool) (x y:Word) (t W:ℕ),
    (if b then r else l).takes x y t W→
    let P:=A*(x.length+1)^e
    ∃u≤P+t,z.takes (b::x) y u (P+W):=by
  let strip:=dropOne (fun v:Bool×Word=>v.1) (fun v=>v.2)
  obtain ⟨L,d,B,k,lc⟩:=forward strip l.device l.out
  obtain ⟨R,j,H,h,rc⟩:=forward strip r.device r.out
  have fee:PolyBound (fun n=>B*(n+2)^k+H*(n+2)^h+3*(n+1)+9):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee
  refine ⟨⟨Choice.program L d R j,Choice.output L d R j⟩,A,e,?_⟩
  intro b x y t W called
  let J:=B*(x.length+2)^k+H*(x.length+2)^h
  have price:J+3*(x.length+1)+9≤A*(x.length+1)^e:=pay x.length
  have stage:∃u≤J+1+t,if b then
      FileCall.Returns R j (Fields.word (b::x)) (Fields.word y) u (J+W)
      else FileCall.Returns L d (Fields.word (b::x)) (Fields.word y) u (J+W):=by
    cases b with
    | false=>
      obtain ⟨u,hu,hz⟩:=lc (false,x) (Fields.word y) t W called
      simp only [Bool.false_eq_true,if_false]
      refine ⟨u,?_,space_mono hz ?_⟩
      · change u≤B*(x.length+2)^k+1+t at hu;dsimp only [J];omega
      · change max (B*(x.length+2)^k) W≤J+W;dsimp only [J];omega
    | true=>
      obtain ⟨u,hu,hz⟩:=rc (true,x) (Fields.word y) t W called
      simp only [if_true]
      refine ⟨u,?_,space_mono hz ?_⟩
      · change u≤H*(x.length+2)^h+1+t at hu;dsimp only [J];omega
      · change max (H*(x.length+2)^h) W≤J+W;dsimp only [J];omega
  obtain ⟨v,hv,hz⟩:=stage
  obtain ⟨u,hu,done_⟩:=Choice.selected L d R j (Fields.word (b::x)) (Fields.word y) v (J+W)
    (by rw [Choice.observed_bit];exact hz)
  refine ⟨u,?_,space_mono done_ ?_⟩
  · change u≤3*(x.length+1)+7+v at hu;omega
  · change max (3*(x.length+1)+5) (J+W)≤A*(x.length+1)^e+W;omega

theorem tagged (default_:Routine) (ns:Fin n→Routine):(∃z:Routine,∃A e:ℕ,∀(i:Fin n) (x y:Word) (t W:ℕ),
    (ns i).takes x y t W→let P:=A*(x.length+1)^e
    ∃u≤P+t,z.takes (Fields.unary i.val++x) y u (P+W)):=by
  induction n with
  | zero=>exact ⟨default_,0,0,fun i=>Fin.elim0 i⟩
  | succ n ih=>
    obtain ⟨rest,B,k,prior⟩:=ih (fun j=>ns j.succ)
    obtain ⟨z,H,h,branch⟩:=marked (ns 0) rest
    have fee:PolyBound (fun t=>B*(t+1)^k+H*(n+1+t+1)^h):=by
      repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
    obtain ⟨A,e,pay⟩:=fee
    refine ⟨z,A,e,?_⟩;intro i
    refine Fin.cases (fun x y t W run_=>?_) (fun j x y t W run_=>?_) i
    · obtain ⟨u,hu,hz⟩:=branch false x y t W run_
      have bound:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (show x.length+1≤n+1+x.length+1 by omega) h)
      have H0:B*(x.length+1)^k+H*(n+1+x.length+1)^h≤A*(x.length+1)^e:=pay x.length
      exact ⟨u,by omega,space_mono hz (by omega)⟩
    · obtain ⟨u,hu,hz⟩:=prior j x y t W run_
      let xs:=Fields.unary j.val++x
      have len:xs.length=j.val+1+x.length:=by rw [show xs=Fields.unary j.val++x from rfl,List.length_append,ResidueSegments.unary_length]
      obtain ⟨v,hv,vz⟩:=branch true xs y u (B*(x.length+1)^k+W) hz
      have ct:=j.isLt
      have bound:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (show xs.length+1≤n+1+x.length+1 by omega) h)
      have H1:B*(x.length+1)^k+H*(n+1+x.length+1)^h≤A*(x.length+1)^e:=pay x.length
      refine ⟨v,by omega,?_⟩
      have eq:Fields.unary j.succ.val++x=true::xs:=by unfold Fields.unary xs;rw [Fin.val_succ,List.replicate_succ];rfl
      rw [eq];exact space_mono vz (by omega)

end Paper7.NativeDfsControl.Routines
#print axioms Paper7.NativeDfsControl.Routines.tagged
