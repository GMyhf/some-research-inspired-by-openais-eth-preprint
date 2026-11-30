import CP131.DiagonalRawHeaders
import CP131.DiagonalPublicProgram
import CP131.DiagonalSourceMeasures

namespace Paper7.CP131.DiagonalRaw.PhysicalHeader
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open NativeBinary NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages DefinitionalCNF PermissionDiagonalOrder
open DiagonalPublicProgram

def scaleT (c : Nat) (x : Term d) := (Term.constant c).times x

def endProgram (N hits augmented mass divisorWidth div128 : Term d) (p H dt : Nat) (full : Bool) : Program d :=
  let degree := N.plus (.constant 2)
  let unused := augmented.minus (hits.times degree)
  let three := (div128.minus (scaleT 2 augmented)).minus unused
  let nominal := (Term.constant (p+8*H*dt)).plus ((scaleT 8 mass).times ((scaleT 2 divisorWidth).plus (.constant 1)))
  .emit ![nominal.minus (.constant 1),degree,augmented.plus unused,
    if full then (scaleT 63 div128).plus three else three, unused,.constant 0,hits,N]

def withMass (N hits augmented depth pow : Term d) (p H dt : Nat) (full : Bool) : Program d :=
  let mass := scaleT 3 pow
  .bind (.divide (scaleT 2 depth) 131072 (by decide))
    (.bind (.divide mass.up 128 (by decide))
      (endProgram N.up.up hits.up.up augmented.up.up mass.up.up index.up index p H dt full))

def withWidth (N hits augmented binaryWidth : Term d) (p H dt : Nat) (full : Bool) : Program d :=
  let depth := ((Term.constant 65536).minus binaryWidth).plus binaryWidth
  .bind (.power ((scaleT 2 depth).minus (.constant 2)))
    (withMass N.up hits.up augmented.up depth.up index p H dt full)

def withBank (N vars clauses hits bank : Term d) (p H dt : Nat) (full : Bool) : Program d :=
  let augmented := hits.plus (scaleT 4 bank)
  let nodes := (vars.plus clauses).plus (scaleT 5 bank)
  let massInput := scaleT 64 ((nodes.plus (scaleT 2 augmented)).plus (.constant 2))
  .bind (.bitWidth (massInput.minus (.constant 1)))
    (withWidth N.up hits.up augmented.up index p H dt full)

def headerProgram (N M H0 : Term d) (p H dt : Nat) (full : Bool) : Program d :=
  let vars := N.plus H0
  let clauses := M.plus vars
  let hits := H0.plus (scaleT 2 vars)
  .bind (.divide ((hits.times (N.plus (.constant 1))).plus (.constant 1)) 2 (by decide))
    (withBank N.up vars.up clauses.up hits.up index p H dt full)

private theorem widthClog (x : Nat) (hx : 0<x) : (x-1).size=Nat.clog 2 x := by
  have exactSize (n : Nat) : n.size=Nat.clog 2 (n+1) := by
    apply Nat.le_antisymm
    · exact Nat.size_le.mpr (Nat.le_pow_clog (by decide:1<2) (n+1))
    · exact (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (Nat.lt_size_self n)
  rw [exactSize,Nat.sub_add_cancel hx]

private theorem widthAll (x : Nat) : (x-1).size=Nat.clog 2 x := by
  cases x with
  | zero => simp
  | succ n => exact widthClog _ (Nat.succ_pos _)

private theorem eight (a b c d e f g h : Term k) (v : Fin k→Nat) :
    (fun i : Fin 8=>(![a,b,c,d,e,f,g,h] i).eval v)=
      ![a.eval v,b.eval v,c.eval v,d.eval v,e.eval v,f.eval v,g.eval v,h.eval v] := by
  funext i;fin_cases i <;> rfl

private theorem maxTerm (x : Nat) : (65536-x)+x=max 65536 x := by omega

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4096 in
theorem programFields (N M H0 : Term d) (v : Fin d→Nat) (p H dt : Nat) (full : Bool) :
    (headerProgram N M H0 p H dt full).result v=(measure (N.eval v) (M.eval v) (H0.eval v) p H dt full).dims := by
  cases full <;>
    simp only [headerProgram,withBank,withWidth,withMass,endProgram,Program.result,Op.value,
      Header.dims,PermissionLucasFile.dimensions,measure,PermissionDiagonalSchedule.width,
      PermissionDiagonalSchedule.lam,PermissionDiagonalSchedule.depth_,PermissionDiagonalSchedule.scale,
      PermissionUniversalSchedule.mass,Bool.false_eq_true,if_false,if_true,eight,
      scaleT,Term.times_value,Term.lifted,index_value,Term.plus,Term.minus,Term.eval,Bin.eval,widthAll,maxTerm]

/-- The scalar values bounded here are computed from the real measurements.
No argument of this predicate is an input tape carrying a prepared header. -/
def rawDims {n : Nat} (F : CNF (Fin n)) : Fin 4→Nat := ![n,F.length,total F,(PermissionIndexedFile.write F).length]

def standard (p H dt : Nat) (full : Bool) := headerProgram (d:=4) (.var 0) (.var 1) (.var 2) p H dt full

def properBound (budget : Term 4) {n : Nat} (F : CNF (Fin n)) (p H dt : Nat) (full : Bool) :=
  (standard p H dt full).Fits (budget.eval (rawDims F)) (rawDims F)

/-- Construct the actual eight token streams on one standard machine from
just the signed CNF. `budget` is a fixed public polynomial term in measured
parameters. Its explicit adequacy condition is independent of the output. -/
theorem originalHeader (budget : Term 4) (p H dt : Nat) (full : Bool) :
    ∃D:Decider,∃o:Fin D.k,∃A e:Nat,∀{n:Nat} (F:CNF (Fin n)),
      n≤(PermissionIndexedFile.write F).length →
      0<budget.eval (rawDims F) → properBound budget F p H dt full →
      Decoder.At D o (Fields.word (PermissionIndexedFile.write F))
        (Fields.word (headerBytes (actual F p H dt full).dims)) (A*((PermissionIndexedFile.write F).length+1)^e) := by
  obtain ⟨P,a,f,A,i,measured,_,correct⟩ := DiagonalMeasure.ordinary
  let base := ((Term.var (k:=4) 3).plus (.constant 1))
  let dst := top base budget
  let prog := standard p H dt full
  obtain ⟨Q,b,g,B,j,physical,printed⟩ := NativePhysicalSlots.Stream.physical (by decide:4≤252)
    (family base budget) (prog.code base budget) budget dst
  let pf : Nat→Nat := fun l=>A*(l+1)^i
  have poly : PolyBound pf := (PolyBound.constant A).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow i)
  obtain ⟨K,d,cap⟩ := (poly.add (PolyBound.constant 1)).add
    ((PolyBound.constant B).mul (((PolyBound.identity.add poly).add (PolyBound.constant 1)).pow j))
  refine ⟨call P a Q,slot a b,K,d,?_⟩
  intro n F vars pos adequate
  let x := Fields.word (PermissionIndexedFile.write F)
  let y := DiagonalMeasure.argument F
  let v := rawDims F
  have get : Decoder.At P a x y (pf x.1) := by
    have h := measured x;rw [show f x=y from correct F vars] at h;exact h
  obtain ⟨grid,_⟩ := power_grid base budget v (memory (PermissionIndexedFile.write F))
  have path := printed v (PermissionIndexedFile.write F) pos
  have finish := emitted prog base budget v _ (dst.eval v) grid adequate
  have exactDims : prog.result v=(actual F p H dt full).dims :=
    (programFields (.var 0) (.var 1) (.var 2) v p H dt full).trans (congrArg Header.dims (exactHeader F p H dt full))
  rw [finish,exactDims] at path
  have final : g y=Fields.word (headerBytes (actual F p H dt full).dims) :=
    (Fields.word_bits _).symm.trans (congrArg Fields.word path)
  have end_ := physical y
  rw [final] at end_
  have yc := Decoder.size get
  obtain ⟨t,ht,halt,home,bits⟩ := Decoder.thenAt get end_
  refine ⟨t,?_,halt,home,bits⟩
  apply ht.trans
  apply le_trans _ (cap x.1)
  change pf x.1+1+B*(y.1+1)^j≤pf x.1+1+B*(x.1+pf x.1+1)^j
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _

end Paper7.CP131.DiagonalRaw.PhysicalHeader
#print axioms Paper7.CP131.DiagonalRaw.PhysicalHeader.programFields
#print axioms Paper7.CP131.DiagonalRaw.PhysicalHeader.originalHeader
