import Paper7.NativeDfsBatchStep
import Paper7.NativeDfsMeasuredIteration
import Paper7.NativeDfsLeafProductLoop

/-! The same physical machine visits every ordinal and retains all
returned bits. Its program contains neither the list length nor an
external call's running time. -/
noncomputable section
namespace Paper7.NativeDfsBatch
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages

def collected (at_:ℕ→Word) (N:ℕ):Word:=(List.range N).flatMap at_
theorem next (at_:ℕ→Word) (n:ℕ):collected at_ (n+1)=collected at_ n++at_ n:=by
  simp only [collected,List.range_succ,List.flatMap_append,List.flatMap_singleton]
theorem prefix_size (at_:ℕ→Word) (i n:ℕ) (small:i≤n):(collected at_ i).length≤(collected at_ n).length:=
  ((List.range_sublist.mpr small).flatMap at_).length_le
theorem entry_size (at_:ℕ→Word) (i n:ℕ) (small:i<n):(at_ i).length≤(collected at_ n).length:=by
  have h:=prefix_size at_ (i+1) n small
  rw [next,List.length_append] at h
  omega
theorem state_size (ctx:Word) (j r:ℕ) (acc:Word):
    (state ctx j r acc).length=2*ctx.length+2*j+2*r+acc.length+3:=by
  simp only [state,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  omega
def scale (ctx:Word) (N:ℕ) (at_:ℕ→Word):ℕ:=ctx.length+N+(collected at_ N).length+1

theorem positive (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
      ∀(ctx:Word) (N:ℕ) (at_:ℕ→Word) (T W:ℕ),0<N→
      (∀j<N,∃u≤T,FileCall.Returns D d (Fields.word (pair ctx (tally j))) (Fields.word (at_ j)) u W)→
      let P:=C*(scale ctx N at_+1)^e
      ∃u≤(N+1)*(P+28*T),FileCall.Returns Z o (Fields.word (state ctx 0 N []))
        (Fields.word (collected at_ N)) u (P+16*W):=by
  obtain ⟨step_,p,A,a,one⟩:=Step.ordinary D d
  obtain ⟨Z,o,B,b,execute⟩:=Exchange.Controller.bounded step_ p
  have all_:PolyBound (fun n=>B*(4*(n+1)+1)^b+116*(4*(n+1)+1)+44*(A*(8*(n+1))^a)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,bill⟩:=all_
  refine ⟨Z,o,C,e,?_⟩
  intro ctx N at_ T W pos entries
  let K:=scale ctx N at_;let L:=4*(K+1);let H:=A*(8*(K+1))^a;let P:=C*(K+1)^e
  let fs:=fun j=>if j=N then collected at_ j else state ctx j (N-j) (collected at_ j)
  have lens (j:ℕ) (hj:j≤N):(fs j).length≤L:=by
    have bound:=prefix_size at_ j N hj
    dsimp only [fs]
    split
    · unfold L K scale;omega
    · rw [state_size];unfold L K scale;omega
  have local_ (j:ℕ) (hj:j<N):∃u≤H+T,FileCall.Returns step_ p (Fields.word (false::fs j))
      (Fields.word (decide (j+1=N)::fs (j+1))) u (H+W):=by
    let f:Step:=⟨ctx,j,N-(j+1),collected at_ j,at_ j⟩
    have left:(N-(j+1))+1=N-j:=by omega
    have before_:f.start=false::fs j:=by
      simp only [Step.start,f,fs,if_neg (Nat.ne_of_lt hj),left]
    have after_:f.result=decide (j+1=N)::fs (j+1):=by
      unfold Step.result
      change (if N-(j+1)=0 then _ else _)=_
      rw [←next]
      by_cases last:j+1=N
      · rw [if_pos (by omega),show decide (j+1=N)=true from decide_eq_true last]
        simp only [fs,if_pos last]
      · rw [if_neg (by omega),show decide (j+1=N)=false from decide_eq_false last]
        simp only [fs,if_neg last]
        rfl
    obtain ⟨u,hu,returned⟩:=entries j hj
    obtain ⟨v,hv,used⟩:=one f u W returned
    have bound:=(entry_size at_ j N hj)
    have size_:f.start.length+f.answer.length+1≤8*(K+1):=by
      rw [before_,List.length_cons]
      have a0:=lens j hj.le
      change (fs j).length≤4*(K+1) at a0
      change (fs j).length+1+(at_ j).length+1≤8*(K+1)
      unfold K scale at *
      omega
    have price:A*(f.start.length+f.answer.length+1)^a≤H:=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size_ _)
    have store:=space_mono used (Nat.add_le_add_right price W)
    rw [before_,after_] at store
    exact ⟨v,by omega,store⟩
  obtain ⟨u,hu,used⟩:=execute N fs L (H+T) (H+W) pos lens local_
  have first_:fs 0=state ctx 0 N []:=by simp [fs,collected,Nat.ne_of_lt pos]
  have last_:fs N=collected at_ N:=if_pos rfl
  rw [first_,last_] at used
  have cap:B*(L+1)^b+116*(L+1)+44*H≤P:=bill K
  change ∃u≤(N+1)*(P+28*T),FileCall.Returns Z o _ _ u (P+16*W)
  refine ⟨u,?_,space_mono used (by omega)⟩
  calc
    u≤B*(L+1)^b+N*(116*(L+1)+28*(H+T)):=hu
    _≤P+N*(P+28*T):=Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
    _≤(N+1)*(P+28*T):=by
      rw [Nat.add_mul N 1,Nat.one_mul,Nat.add_comm P (N*(P+28*T))]
      exact Nat.add_le_add_left (Nat.le_add_right ..) _

end Paper7.NativeDfsBatch
#print axioms Paper7.NativeDfsBatch.positive
