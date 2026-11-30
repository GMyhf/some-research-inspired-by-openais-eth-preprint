import Paper7.NativeValueSpaceExecution

/-! A polynomial-time oracle verifier can be run by an ordinary
polynomial-space machine whenever its fixed oracle can. Its whole
counting function is then obtained by the physical witness enumerator,
with no exponential space allowance. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceCount
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation Relativized
  ReductionLanguages CircuitEncoding.Code MainUniform Numbers
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 900000
variable {A:Files.Word→Bool}
def clock (V:Complexity.Verifier A) (x:Input):ℕ:=width V.coefficient V.degree x+1
def verdict (V:Complexity.Verifier A) (x:Input):Bool:=(SpaceWindow.actual V.device A x (clock V x)).register V.device.accept
theorem stable (M:Relativized.Machine q k) (a:Files.Word→Bool) (x:Input) (t T:ℕ) (le:t≤T)
    (stop:M.command (SpaceWindow.actual M a x t)=.halt):SpaceWindow.actual M a x T=SpaceWindow.actual M a x t:=by
  unfold SpaceWindow.actual at stop ⊢
  conv_lhs=>rw [show T=t+(T-t) by omega,Relativized.Machine.execute_add,Relativized.Machine.stays _ _ _ _ _ stop]

theorem decided (V:Complexity.Verifier A) (x:Input):verdict V x=true ↔ Complexity.Accept A V.device x:=by
  obtain ⟨t,le,stop,correct⟩:=Complexity.accepted V x
  have eq:=stable V.device A x t (clock V x) (by change t≤V.coefficient*(x.1+1)^V.degree+1;omega) stop
  unfold verdict;rw [eq]
  simpa only [SpaceWindow.actual,Relativized.Machine.readout,stop] using correct

theorem verified (V:Complexity.Verifier A) (work:SpaceFile.Runs id (fun q=>[A q])):
    SpaceFile.Runs Fields.bits (fun x=>[verdict V x]):=by
  let M:=V.device;let T:=clock V
  let w:=fun x=>SpaceWindow.win M A Fields.bits T x (T x)
  have full:=SpaceWindow.simulated M A Fields.bits T (width_file V.coefficient V.degree).successor (fun _=>Nat.zero_lt_succ _) work
  apply SpaceFile.congr (SpaceFile.then_ full (SpaceFile.ordinary ((SpaceWindow.registers M.accept).reindex w)))
  intro x;change [(SpaceWindow.actual M A (Fields.word (Fields.bits x)) (T x)).register M.accept]=_
  rw [Fields.word_bits];rfl

theorem relative_paths (V:Complexity.Verifier A) (c d:ℕ) (work:SpaceFile.Runs id (fun q=>[A q])):
    SpaceFile.Runs Fields.bits (fun x=>field (width c d x+1) (Complexity.paths V c d x)):=by
  let N:=width c d
  let query:=fun p:Padding.Var N=>ReductionLanguages.pair p.1 p.2
  let yes:=fun p:Padding.Var N=>verdict V (query p)
  have ready:input Fields.bits N=Fields.bits∘query:=by funext p;exact (ShortWitness.original_pair p.1 p.2).symm
  have tested:SpaceFile.Runs (input Fields.bits N) (fun p=>[yes p]):=by rw [ready];exact SpaceFile.reindex (verified V work) query
  apply SpaceFile.congr (original Fields.bits N yes (width_file c d) tested)
  intro x;apply congrArg (field (N x+1));apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro y;exact decided V _

theorem raw_relative (F:Input→ℕ) (member:Complexity.SharpP A F) (work:SpaceFile.Runs id (fun q=>[A q])):
    SpaceFile.Runs id (fun q=>[CountBits.oracle F q]):=by
  obtain ⟨V,c,d,same⟩:=member
  let w:=fun x=>width c d x+1
  have small(x:Input):F x<2^w x:=by
    rw [same x];have cap:=Nat.card_le_card_of_injective (Subtype.val:{y:Fin (width c d x)→Bool//Complexity.Accept A V.device (ReductionLanguages.pair x y)}→_) Subtype.val_injective
    rw [Nat.card_fun,show Nat.card Bool=2 from by rw [Nat.card_eq_fintype_card,Fintype.card_bool],Nat.card_fin] at cap
    change _<2^(width c d x+1);rw [pow_succ];have pos:=Nat.two_pow_pos (width c d x)
    change Complexity.paths V c d x≤2^width c d x at cap;omega
  exact raw_bits F w small (SpaceFile.congr (relative_paths V c d work) (fun x=>congrArg (field (w x)) (same x).symm))

end Paper7.NativeValueOracle.SpaceCount
#print axioms Paper7.NativeValueOracle.SpaceCount.verified
#print axioms Paper7.NativeValueOracle.SpaceCount.raw_relative
