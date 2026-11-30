import Paper7.NormalBarrierSparseWalshCITapeLinearLoop
import Paper7.NormalBarrierSparseWalshCITapeLinearPipeline

/-! Bound a composed ordinary loop by one allocation volume, including
its actual first and last packaging and every callback clock.
Neither the input length nor an intermediate tape length is squared. -/
namespace Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def Across {α:Type} (src x y:α→Word) (N:α→ℕ):Prop:=∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p,
  ∃t≤N p*(A*((src p).length+1)^e),FileCall.Returns D o (Fields.word (x p)) (Fields.word (y p)) t t
theorem followed {α:Type} {s x y:α→Word} {N:α→ℕ} (pos:∀a,0<N a) (first:Fast s x N) (second:Across s x y N):Fast s y N := by
  obtain ⟨D,o,A,a,left⟩:=first;obtain ⟨V,i,B,b,right⟩:=second
  have poly:PolyBound (fun n=>A*(n+1)^a+1+B*(n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,fee⟩:=poly;refine ⟨call D o V,slot o i,K,k,?_⟩;intro h
  obtain ⟨t,ct,st⟩:=left h;obtain ⟨u,cu,su⟩:=right h
  obtain ⟨w,cw,sw⟩:=FileCall.executed D o V i _ _ _ _ _ _ _ st su
  refine ⟨w,le_trans ?_ (Nat.mul_le_mul_left (N h) (fee (s h).length)),TapeSort.clock sw⟩
  simp only [Nat.mul_add,Nat.mul_one];have positive:=pos h;omega

theorem repeated {α:Type} (src:α→Word) (N n:α→ℕ) (state:α→ℕ→Word)
    (vol:∀a,0<N a) (pos:∀a,0<n a) (number:∃G g:ℕ,∀a,n a≤G*((src a).length+1)^g)
    (size:∃S s:ℕ,∀a,∀j≤n a,(state a j).length≤N a*(S*((src a).length+1)^s))
    (step:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀a,∀j<n a,∃u≤((false::state a j).length+1)*(A*((src a).length+1)^e),
      FileCall.Returns D o (Fields.word (false::state a j)) (Fields.word (decide (j+1=n a)::state a (j+1))) u u):
    Across src (fun a=>state a 0) (fun a=>state a (n a)) N := by
  obtain ⟨G,g,count⟩:=number;obtain ⟨S,s,space⟩:=size;obtain ⟨D,o,A,e,run⟩:=step
  obtain ⟨V,i,C,loop⟩:=LoopFrame.run D o
  let fit:=fun h:ℕ=>S*(h+1)^s
  let rate:=fun h:ℕ=>A*(h+1)^e
  let len:=fun h:ℕ=>G*(h+1)^g
  let raw:=fun h:ℕ=>((len h+1)*C)*(fit h+(fit h+2)*rate h+1)
  have poly:PolyBound raw:=by
    dsimp only [raw,len,fit,rate];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨P,k,fee⟩:=poly;refine ⟨V,i,P,k,?_⟩;intro a
  let h:=(src a).length;let v:=N a;let L:=v*fit h;let T:=v*((fit h+2)*rate h)
  have z:0<v:=vol a
  have local_ (j:ℕ) (hj:j<n a):∃u≤T,FileCall.Returns D o (Fields.word (false::state a j))
      (Fields.word (decide (j+1=n a)::state a (j+1))) u u:=by
    obtain ⟨u,cu,stop⟩:=run a j hj
    have lim:(state a j).length≤v*fit h:=space a j hj.le
    have width:(state a j).length+1+1≤v*(fit h+2):=by rw [Nat.mul_add];omega
    refine ⟨u,cu.trans ?_,stop⟩;change ((state a j).length+1+1)*rate h≤_
    exact (Nat.mul_le_mul_right _ width).trans_eq (Nat.mul_assoc ..)
  obtain ⟨u,cu,su⟩:=loop (n a) (state a) L T (pos a) (space a) local_
  have step_:L+T+1≤v*(fit h+(fit h+2)*rate h+1):=by dsimp only [L,T];rw [Nat.mul_add,Nat.mul_one,Nat.mul_add];omega
  have count_:n a+1≤len h+1:=Nat.add_le_add_right (count a) 1
  refine ⟨u,cu.trans (le_trans ?_ (Nat.mul_le_mul_left v (fee h))),su⟩
  calc
    _≤((len h+1)*C)*(v*(fit h+(fit h+2)*rate h+1)):=Nat.mul_le_mul (Nat.mul_le_mul_right _ count_) step_
    _=v*raw h:=by dsimp only [raw];ring
end Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
#print axioms Paper7.NormalBarrier.SparseWalshCI.LinearPipeline.repeated
