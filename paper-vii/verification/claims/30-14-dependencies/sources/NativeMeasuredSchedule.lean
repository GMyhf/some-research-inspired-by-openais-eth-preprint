import CP131.DiagonalUniformHeader
import Paper7.NativeDfsNamedBundle
import Paper7.NativeDfsFileCallback
import Paper7.NativeValueCNFHeader
import Paper7.WordClassPhysicalLists

/-! Use the delivered measured public program, changing only the last
instruction from emitting all tagged header fields to one physical unary
field. Upstream measurement, operands, loop caps, and proof of exact
values are preserved. No bound or arithmetic in the input is advice. -/
noncomputable section
namespace Paper7.DiagonalCompose.MeasuredSchedule
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open NativeBinary NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages DefinitionalCNF PermissionDiagonalOrder
open NativeDfsControl.Files NativeValueOracle.CNFPad WordClass.Physical
open CP131.DiagonalRaw CP131.DiagonalPublicProgram CP131.DiagonalRaw.PhysicalHeader

def unaryCode (i : Fin 8) (base lim : Term k) : Program k→Plan k
  | .emit fields => times (fields i) (literal [true])
  | .bind op p => op.bind base lim (unaryCode i base.up lim.up p)

theorem unary_emitted (i : Fin 8) (p : Program k) (base lim : Term k)
    (v : Fin k→Nat) (m : Int→Bool) (C : Nat)
    (grid : Powers m (base.eval v) (lim.eval v) C) (fits : p.Fits (lim.eval v) v) :
    text_ (lim.eval v) m C (unaryCode i base lim p) v=tally (p.result v i) := by
  induction p with
  | emit fields =>
    change text_ (lim.eval v) m C (times (fields i) (literal [true])) v=tally ((fields i).eval v)
    rw [repeat_ _ _ _ _ _ _ (fits i)]
    simp [literal_,tally,←List.map_eq_flatMap,List.map_const']
  | bind op p ih =>
    change text_ _ _ _ (op.bind base lim _) v=_
    rw [selectedOp op base lim _ v m C grid fits.1]
    have next := ih base.up lim.up (extend v (op.value v))
      (by simpa only [Term.lifted] using grid) (by simpa only [Term.lifted] using fits.2)
    simpa only [Term.lifted] using next

abbrev SourceJob := {a : Job // a.n≤(raw a).length}

theorem originalField (p H dt : Nat) (full : Bool) (i : Fin 8) :
    Num (fun a : SourceJob=>raw a.1)
      (fun a=>(actual a.1.F p H dt full).dims i) := by
  obtain ⟨P,a,f,A,j,measured,_,correct⟩ := CP131.DiagonalMeasure.ordinary
  let budget := sufficient p H dt full
  let base := ((Term.var (k:=4) 3).plus (.constant 1))
  let dst := top base budget
  let prog := standard p H dt full
  obtain ⟨Q,b,g,B,k,physical,printed⟩ := NativePhysicalSlots.Stream.physical (by decide:4≤252)
    (family base budget) (unaryCode i base budget prog) budget dst
  obtain ⟨K,d,clk⟩ := NativeGraphProgram.composed measured physical
  refine ⟨call P a Q,slot a b,g∘f,K,d,clk,?_⟩
  intro job
  let F := job.1.F
  let y := CP131.DiagonalMeasure.argument F
  let v := rawDims F
  obtain ⟨pos,adequate⟩ := sufficientFor F p H dt full job.property
  obtain ⟨grid,_⟩ := power_grid base budget v (memory (PermissionIndexedFile.write F))
  have path := printed v (PermissionIndexedFile.write F) pos
  have finish := unary_emitted i prog base budget v _ (dst.eval v) grid adequate
  have exactDims : prog.result v=(actual F p H dt full).dims :=
    (programFields (.var 0) (.var 1) (.var 2) v p H dt full).trans
      (congrArg Header.dims (exactHeader F p H dt full))
  rw [finish,exactDims] at path
  have final : g y=Fields.word (tally ((actual F p H dt full).dims i)) :=
    (Fields.word_bits _).symm.trans (congrArg Fields.word path)
  change g (f (Fields.word (PermissionIndexedFile.write F)))=_
  rw [correct F job.property]
  exact final

theorem width_lower {n : Nat} (F : CNF (Fin n)) (p H dt : Nat) (full : Bool) :
    2≤(actual F p H dt full).width := by
  let G := CNFCloning.encode F
  let j := n+1
  let M := PermissionDiagonalGeometry.mass_ G j
  have hp : 0<2^(PermissionDiagonalSchedule.lam
      (PermissionDiagonalGeometry.s₁ G j) (PermissionDiagonalGeometry.m₁ G j)-2) :=
    Nat.two_pow_pos _
  have mass : 1≤M := by
    change 1≤3*2^(PermissionDiagonalSchedule.lam
      (PermissionDiagonalGeometry.s₁ G j) (PermissionDiagonalGeometry.m₁ G j)-2)
    omega
  have order : 1≤PermissionDiagonalGeometry.order_ G j+2+1 := by omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 8 mass) order
  change 2≤p+8*H*dt+8*M*(PermissionDiagonalGeometry.order_ G j+2+1)
  omega

/-- These are the same five fields used by the coefficient machine. The
header stores width minus one; positive nominal width is established by
the actual schedule for the selected specialization. -/
theorem fields (p H dt : Nat) (full : Bool) :
    let src := fun a : SourceJob=>raw a.1
    let scheduled :=  fun a : SourceJob=>actual a.1.F p H dt full
    Num src (fun a=>(scheduled a).width) ∧ Num src (fun a=>(scheduled a).d) ∧
    Num src (fun a=>(scheduled a).twos) ∧ Num src (fun a=>(scheduled a).threes) ∧
    Num src (fun a=>(scheduled a).fives) := by
  refine ⟨?_,originalField p H dt full 1,originalField p H dt full 2,
    originalField p H dt full 3,originalField p H dt full 4⟩
  apply (originalField p H dt full 0).successor.congr
  intro a
  exact congrArg tally (Nat.sub_add_cancel ((by decide : 1≤2).trans (width_lower a.1.F p H dt full)))

#print axioms unary_emitted
#print axioms originalField
#print axioms width_lower
#print axioms fields
end Paper7.DiagonalCompose.MeasuredSchedule
