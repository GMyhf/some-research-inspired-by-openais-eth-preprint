import Paper7.NativeDfsLeafFactorStep
import Paper7.NativeDfsMeasuredIteration
/-! All vertices of one mask are processed by the same true ordinary
machine. Work space is independent of the combined time of its
vertex evaluators, which can use arbitrary internal algorithms. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.Product
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open PermissionModulusSchedule
open scoped BigOperators

def total {s w ell:ℕ} (initial:Element s w ell) (at_:ℕ→Element s w ell) (n:ℕ):Element s w ell:=
  (List.range n).foldl (fun acc i=>acc*at_ i) initial

theorem next {s w ell:ℕ} (initial:Element s w ell) (at_:ℕ→Element s w ell) (j:ℕ):
    total initial at_ (j+1)=total initial at_ j*at_ j:=by simp [total,List.range_succ]

theorem total_eq {s w ell:ℕ} (initial:Element s w ell) (at_:ℕ→Element s w ell) (j:ℕ):
    total initial at_ j=initial*∏i∈Finset.range j,at_ i:=by
  induction j with
  | zero=>simp [total]
  | succ j ih=>rw [next,ih,Finset.prod_range_succ,mul_assoc]

def scale (ctx:List Bool) (s w ell N:ℕ):ℕ:=ctx.length+(head s w ell).length+N+ell*degree s*w+1

theorem pair_size (a b:List Bool):(pair a b).length=2*a.length+b.length+1:=by
  change (Fields.unary _++(_++_)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length];omega

theorem state_size (ctx:List Bool) (s w ell j r:ℕ) (x:Element s w ell):
    (state ctx s w ell j r x).length=4*ctx.length+2*(head s w ell).length+2*j+2*r+ell*degree s*w+5:=by
  simp only [state,pair_size,tally,List.length_replicate,RingFiles.width];omega

theorem positive (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
      ∀(ctx:List Bool) (s w ell N:ℕ) (initial:Element s w ell) (at_:ℕ→Element s w ell) (T W:ℕ),0<N→
      (∀j<N,∃u≤T,FileCall.Returns D d (Fields.word (pair ctx (tally j))) (Fields.word (block s w ell (at_ j))) u W)→
      let P:=C*(scale ctx s w ell N+1)^e
      ∃u≤(N+1)*(P+28*T),FileCall.Returns Z o (Fields.word (state ctx s w ell 0 N initial))
        (Fields.word (block s w ell (total initial at_ N))) u (P+16*W):=by
  obtain ⟨step_,p,A,a,one⟩:=Factor.ordinary D d
  obtain ⟨Z,o,B,b,execute⟩:=Exchange.Controller.bounded step_ p
  have all_:PolyBound (fun n=>B*(8*(n+1)+1)^b+116*(8*(n+1)+1)+44*(A*(10*(n+1))^a)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,bill⟩:=all_;refine ⟨Z,o,C,e,?_⟩
  intro ctx s w ell N initial at_ T W pos entries
  let K:=scale ctx s w ell N;let L:=8*(K+1);let H:=A*(10*(K+1))^a;let P:=C*(K+1)^e
  let V:=fun j=>total initial at_ j
  let fs:=fun j=>if j=N then block s w ell (V j) else state ctx s w ell j (N-j) (V j)
  have lens (j:ℕ) (hj:j≤N):(fs j).length≤L:=by
    dsimp only [fs];split
    · rw [RingFiles.width];unfold L K scale;omega
    · rw [state_size];unfold L K scale;omega
  have local_ (j:ℕ) (hj:j<N):∃u≤H+T,FileCall.Returns step_ p (Fields.word (false::fs j)) (Fields.word (decide (j+1=N)::fs (j+1))) u (H+W):=by
    let f:Factor:=⟨s,w,ell,j,N-(j+1),ctx,V j,at_ j⟩
    have left:(N-(j+1))+1=N-j:=by omega
    have before_:f.start=false::fs j:=by simp only [Factor.start,f,fs,if_neg (Nat.ne_of_lt hj),left]
    have after_:f.result=decide (j+1=N)::fs (j+1):=by
      have val_:f.updated=V (j+1):=(next initial at_ j).symm
      unfold Factor.result;rw [val_];change (if N-(j+1)=0 then _ else _)=_
      by_cases last:j+1=N
      · rw [if_pos (by omega),show decide (j+1=N)=true from decide_eq_true last];simp only [fs,if_pos last];rfl
      · rw [if_neg (by omega),show decide (j+1=N)=false from decide_eq_false last];simp only [fs,if_neg last];rfl
    obtain ⟨u,hu,returned⟩:=entries j hj
    obtain ⟨v,hv,used⟩:=one f u W returned
    have size_:f.start.length+f.response.length+1≤10*(K+1):=by
      rw [before_,List.length_cons];have a0:=lens j (by omega)
      change _+(block s w ell (at_ j)).length+1≤_;rw [RingFiles.width];change (fs j).length≤8*(K+1) at a0;have fwidth:ell*degree s*w≤K:=by unfold K scale;omega
      omega
    have price:A*(f.start.length+f.response.length+1)^a≤H:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size_ _)
    have store:=space_mono used (Nat.add_le_add_right price W)
    rw [before_,after_] at store
    exact ⟨v,by omega,store⟩
  obtain ⟨u,hu,used⟩:=execute N fs L (H+T) (H+W) pos lens local_
  have first_:fs 0=state ctx s w ell 0 N initial:=by simp [fs,V,total,Nat.ne_of_lt pos]
  have last_:fs N=block s w ell (total initial at_ N):=if_pos rfl
  rw [first_,last_] at used
  have cap:B*(L+1)^b+116*(L+1)+44*H≤P:=bill K
  change ∃u≤(N+1)*(P+28*T),FileCall.Returns Z o _ _ u (P+16*W)
  refine ⟨u,?_,space_mono used (by omega)⟩
  calc u≤B*(L+1)^b+N*(116*(L+1)+28*(H+T)):=hu
       _≤P+N*(P+28*T):=Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
       _≤(N+1)*(P+28*T):=by rw [Nat.add_mul N 1,Nat.one_mul, Nat.add_comm P (N*(P+28*T))];exact Nat.add_le_add_left (Nat.le_add_right ..) _
end Paper7.NativeDfsLeaf.Product
#print axioms Paper7.NativeDfsLeaf.Product.positive
