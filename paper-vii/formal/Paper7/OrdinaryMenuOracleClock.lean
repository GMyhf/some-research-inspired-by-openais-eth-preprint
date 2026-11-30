import Paper7.OrdinaryMenuOracleRound

/-! Actual elapsed time for the complete sequence of adaptive rounds.
Each visit is determined by the previous physical oracle answers. At
the last visit the same machine reads the verdict and halts. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OraclePost.Engine
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open OracleHost NormalBarrier Scratch.Map
variable {U:Type} {A:Files.Word→Bool} {T:U→ℕ} {S:U→ℕ→Files.Word} {answer:U→Bool}
variable {B:Bank A T S answer} (E:Engine B)
private def boundary (x:U) (j:ℕ):Files.Word:=if j=T x then done_ (answer x) else start (S x j)
theorem visits (x:U) (h q:ℕ) (pos:0<T x)
    (stateBound:∀j≤T x,(S x j).length≤h)
    (batchBound:∀j:Fin (T x),(records (B.queries ⟨x,j⟩)).length≤q) (j:ℕ) (within:j≤T x):
    Reaches E.program E.port A (j*((1+2*q)*E.price (fileCapacity h q))) (start (S x 0))
      (boundary (T:=T) (S:=S) (answer:=answer) x j):=by
  induction j with
  | zero=>
    rw [boundary,if_neg (by omega)]
    intro elapsed previous
    exact ⟨0,by simp,previous,rfl⟩
  | succ j ih=>
    have live:j<T x:=within
    let v:Visit T:=⟨x,⟨j,live⟩⟩
    have prefix_:=ih live.le
    rw [boundary,if_neg live.ne] at prefix_
    have lim:Limits (B:=B) v h q:=⟨stateBound j live.le,stateBound (j+1) within,batchBound v.2⟩
    have whole:=Reaches.then_ E.program E.port A prefix_ (E.round v lim)
    simpa only [Nat.succ_mul] using whole
theorem halted (x:U) (h q:ℕ) (pos:0<T x)
    (stateBound:∀j≤T x,(S x j).length≤h)
    (batchBound:∀j:Fin (T x),(records (B.queries ⟨x,j⟩)).length≤q):
    let Z:=OracleHost.device E.program E.port
    let input:=Fields.word (record (start (S x 0)))
    ∃t≤T x*((1+2*q)*E.price (fileCapacity h q))+10,
      Z.command (Z.execute A 0 (Z.initial input) t)=.halt ∧
      Z.readout (Z.execute A 0 (Z.initial input) t)=answer x:=by
  have visit:=E.visits x h q pos stateBound batchBound (T x) le_rfl
  rw [boundary,if_pos rfl] at visit
  let zeros:Keep E.program E.port:=⟨fun _=>false,fun _=>false,fun _=>false⟩
  obtain ⟨u,hu,z,done⟩:=visit 0 zeros
  obtain ⟨v,hv,move⟩:=OracleHost.inspect E.program E.port A (0+u) z.first z.second z.third false true (answer x) []
  have pair_:=OracleHost.terminal E.program E.port z.first z.second z.third (answer x) []
  refine ⟨u+v,by omega,?_⟩
  dsimp only
  rw [OracleHost.initial,Relativized.Machine.execute_add]
  let Z:=OracleHost.device E.program E.port
  let final_:=site E.program E.port z.first z.second z.third (OracleHeader.operation (false,true,answer x))
    (false,true,answer x) (record [false,true,answer x]) []
  have reached : Z.execute A (0+u) (Z.execute A 0 (home E.program E.port zeros (start (S x 0))) u) v=final_ :=
    (congrArg (fun state=>Z.execute A (0+u) state v) done).trans move
  change Z.command (Z.execute A (0+u) (Z.execute A 0 (home E.program E.port zeros (start (S x 0))) u) v)=.halt ∧
    Z.readout (Z.execute A (0+u) (Z.execute A 0 (home E.program E.port zeros (start (S x 0))) u) v)=answer x
  rw [reached]
  have stop_ : Z.command final_=.halt:=pair_.1
  exact ⟨stop_,by rw [Relativized.Machine.readout,stop_];exact pair_.2⟩
end Paper7.OrdinaryMenuPublic.OraclePost.Engine
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.Engine.halted
