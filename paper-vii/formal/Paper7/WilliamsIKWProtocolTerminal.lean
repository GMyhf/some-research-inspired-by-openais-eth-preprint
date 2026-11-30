import Paper7.WilliamsIKWProtocolRun

/-! The last verifier equation evaluates the scaled original occurrence
formula on the full challenge path. Variable positions are read from the
canonical C1 compilation and the integer vector is cut on a word boundary. -/
noncomputable section
namespace Paper7.WilliamsIKW.Deployment.Run
open WilliamsHierarchy WilliamsTableau CircuitLanguages ReductionLanguages
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers SumCheck NativeBinary
variable {L:Language} {P:Plan L}
def J_ (u:Run P) := Case.J P u.a
theorem raw_ : Computes (tape (P:=P)) (CNFPad.raw∘J_) := case_.then_ ((Case.job_file P).reindex a)
theorem variables_ : N (tape (P:=P)) (fun u=>u.J_.n) := by
  let f:=fun u:Run P=>CircuitEncoding.Code.field u.J_.b u.J_.n
  have index (u:Run P) : BinaryIndex.value (f u)=u.J_.n :=
    BinaryIndex.field_val _ _ ((Nat.le_add_right _ _).trans_lt (CNFPad.old_range u.J_))
  have bin:=Capped.totalize (raw_.then_ (CNFPad.variables_binary.computes.reindex (J_ (P:=P))))
  apply (CNFPad.bounded_number tape f (fun u=>(CNFPad.raw u.J_).length) bin (Capped.totalize raw_).length_
    (fun u=>(index u).le.trans (Case.limits P u.a).1)).computes.congr
  exact fun u=>congrArg tally (index u)
def terminalPoint (u:Run P) : Compact.Point := ⟨u.J_,u.W,Nat.succ_pos _,Sample.leading u.path u.J_.n⟩
attribute [local irreducible] Compact.job Compact.expr in
set_option maxHeartbeats 600000 in
theorem terminal_point : Computes (tape (P:=P)) (Compact.Point.file∘terminalPoint) := by
  have data_:=(WilliamsLex.split_file (mul (variables_ (P:=P)) w_) path_file).first
  have bank_:Computes tape (Compact.Point.bank∘terminalPoint (P:=P)) := by
    apply data_.congr;intro u
    have room:u.J_.n≤u.path.length:=u.path_length.symm ▸ ((Case.limits P u.a).1.trans (Case.limits P u.a).2.1)
    exact Sample.cut u.path u.J_.n u.W room
  exact w_.both (raw_.both bank_)
def finalValue (u:Run P) := Grid.scale u.R*(Compact.expr u.J_).at_ u.path
theorem terminal_file : Words.Out (tape (P:=P)) W finalValue := by
  have raw:=terminal_point.then_ (Compact.Point.evaluated.reindex (terminalPoint (P:=P)))
  have point:Words.Out tape W (fun u:Run P=>(Compact.expr u.J_).at_ u.path) := raw.congr (fun u=>
    congrArg (fun z:ℤ=>encode u.W (z:FinitePrecision.Word u.W)) (Sample.point_eq u.J_ u.path))
  exact Words.arithmetic _ _ _ _ .mul (Grid.Machine.scale_ format) point
theorem terminal_fit (u:Run P) : Precision.Fits u.finalValue u.H :=
  Registers.final_ u.J_ u.R u.Q (Case.limits P u.a).2.2.1 u.path u.path_ok
end Paper7.WilliamsIKW.Deployment.Run
#print axioms Paper7.WilliamsIKW.Deployment.Run.terminal_file
#print axioms Paper7.WilliamsIKW.Deployment.Run.terminal_fit

