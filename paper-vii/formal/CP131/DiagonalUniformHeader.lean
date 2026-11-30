import CP131.DiagonalPhysicalHeaders
import CP131.DiagonalProgramBounds

namespace Paper7.CP131.DiagonalRaw.PhysicalHeader
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativeFamilyBounds
open DefinitionalCNF PermissionDiagonalOrder DiagonalPublicProgram

/-- The largest derived exponential is one third of the physical diagonal
mass. Its fixed cutoff is a large constant independent of the input. -/
def massConst := 3*(2^65536+128)^2

def scaleBound (L : Nat) :=
  let s := L+1
  let old := 5*s
  let bank := old*s+1
  (5*s+5*bank)+2*(old+4*bank)+2

def seedSize (L : Nat) := L+massConst*(scaleBound L)^2

def seedTerm (L : Term d) :=
  let s := L.plus (.constant 1)
  let old := scaleT 5 s
  let bank := (old.times s).plus (.constant 1)
  let scale := ((old.plus (scaleT 5 bank)).plus (scaleT 2 (old.plus (scaleT 4 bank)))).plus (.constant 2)
  L.plus (scaleT massConst (scale.times scale))

private theorem seedValue (L : Term d) (v : Fin d→Nat) : (seedTerm L).eval v=seedSize (L.eval v) := by
  simp only [seedTerm,scaleT,Term.plus,Term.eval,Bin.eval,Term.times_value,seedSize,scaleBound,pow_two]

private theorem exactSize (x : Nat) : (x-1).size=Nat.clog 2 x := by
  cases x with
  | zero => simp
  | succ x =>
    change x.size=Nat.clog 2 (x+1)
    apply Nat.le_antisymm (Nat.size_le.mpr (Nat.le_pow_clog (by decide:1<2) (x+1)))
    exact (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (Nat.lt_size_self x)

private theorem maxEq (x : Nat) : 65536-x+x=max 65536 x := by omega

set_option linter.unusedSimpArgs false in
private theorem powerBound (N M HH : Term d) (v : Fin d→Nat) (p H dt L : Nat) (full : Bool)
    (vars : N.eval v≤L) (clauses : M.eval v≤L) (lits : HH.eval v≤L) :
    (headerProgram N M HH p H dt full).HasPowers v (seedSize L) := by
  let n := N.eval v
  let h := HH.eval v
  let m := M.eval v
  let clones := n+h
  let hits := h+2*clones
  let bank := (hits*(n+1)+1)/2
  let nodes := clones+(m+clones)+5*bank
  let aug := hits+4*bank
  let W := L+1
  let topBank := 5*W*W+1
  have hitCap : hits≤5*W := by dsimp [hits,clones,n,h,W];omega
  have kCap : bank≤topBank := by
    apply (Nat.div_le_self ..).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul hitCap (by dsimp [n,W];omega)) 1
  have nodeCap : nodes≤5*W+5*topBank := by dsimp [nodes,clones,n,h,m,W] at *;omega
  have augCap : aug≤5*W+4*topBank := by dsimp only [aug];omega
  have sc : PermissionDiagonalSchedule.scale nodes (2*aug) ≤ scaleBound L := by
    change nodes+2*aug+2 ≤ (5*W+5*topBank)+2*(5*W+4*topBank)+2;omega
  have quad := PermissionDiagonalSchedule.quadratic nodes (2*aug)
  let power := 2^(PermissionDiagonalSchedule.lam nodes (2*aug)-2)
  change 3*power≤massConst*(PermissionDiagonalSchedule.scale nodes (2*aug))^2 at quad
  have upper := quad.trans (Nat.mul_le_mul_left massConst (Nat.pow_le_pow_left sc 2))
  have want : power≤seedSize L := by unfold seedSize;omega
  simp only [headerProgram,withBank,withWidth,withMass,endProgram,Program.HasPowers,Op.HasPower,
    Op.value,true_and,and_true,scaleT,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,
    Term.lifted,index_value,exactSize,maxEq]
  exact want

/-- A fixed polynomial term in the measured source parameters supplies all
operands and every byte loop. It does not depend on advice or an external
bound for individual instances. -/
def sufficient (p H dt : Nat) (full : Bool) : Term 4 :=
  (feeTerm (seedTerm (.var 3)) (standard p H dt full).fee).plus (.constant 1)

theorem sufficientFor {n : Nat} (F : CNF (Fin n)) (p H dt : Nat) (full : Bool)
    (charged : n≤(PermissionIndexedFile.write F).length) :
    0<(sufficient p H dt full).eval (rawDims F) ∧ properBound (sufficient p H dt full) F p H dt full := by
  let v := rawDims F
  let L := (PermissionIndexedFile.write F).length
  have length_ : L=3*PermissionIndexedFile.width n F.length+1+F.length+
      total F*(PermissionIndexedFile.width n F.length+2) := PermissionIndexedFile.length F
  have hb : total F≤total F*(PermissionIndexedFile.width n F.length+2) := Nat.le_mul_of_pos_right _ (by omega)
  have all : ∀i,v i≤L := by
    intro i;fin_cases i
    · exact charged
    · change F.length≤L;omega
    · change total F≤L;omega
    · rfl
  have base : (seedTerm (.var 3)).eval v=seedSize L := seedValue ..
  have pow := powerBound (.var 0) (.var 1) (.var 2) v p H dt L full (all 0) (all 1) (all 2)
  let prog := standard p H dt full
  have fit := fitsFee prog v (seedSize L) (fun i=>(all i).trans (Nat.le_add_right ..)) pow
  have eq : (sufficient p H dt full).eval v=prog.fee.eval (seedSize L)+1 := by
    change (feeTerm (seedTerm (.var 3)) prog.fee).eval v+1=_;rw [fee_term,base]
  refine ⟨by change 0<(sufficient p H dt full).eval v;rw [eq];omega,?_⟩
  change prog.Fits ((sufficient p H dt full).eval v) v
  rw [eq]
  exact fitsLarger prog v _ _ (Nat.le_succ _) fit

end Paper7.CP131.DiagonalRaw.PhysicalHeader
#print axioms Paper7.CP131.DiagonalRaw.PhysicalHeader.sufficientFor
