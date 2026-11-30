import Paper7.AlgebraPermissionRightBareSlice
import Paper7.AlgebraPermissionRightDensePorts
import Paper7.AlgebraPermissionRightScheduleTerms

/-! The compact right-endpoint geometry file, produced on one ordinary
machine directly from the original indexed CNF. Its address width grows
logarithmically with the real source size. -/
namespace Paper7.PermissionRightBareGeometry
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionUniversalSchedule
open SourceSeats PermissionRightPageNumber PermissionRightPortNumber PermissionRightBareParameters
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
noncomputable section
variable {n:ℕ} (F:CNF (Fin n))
abbrev k:=lengthExp (n+F.length) (occ F)-2
abbrev b:=PermissionUniversalSchedule.copies (lambda (n+F.length) (occ F)) (lengthExp (n+F.length) (occ F))
abbrev h:=occ F
def space:2*h F≤C (b F):=by simpa only [C,Fintype.card_prod,Fintype.card_fin] using room (n+F.length) (occ F)
def wire:Term 6:=.var 4
def u:Term 6:=index
def bits:Term 6:=(Term.constant 131072).times ((Term.var 0).plus (.constant 9))
def aa:=PermissionRightScheduleTerms.alphabet u
def cc:=PermissionRightScheduleTerms.copies_ u
def ww:=PermissionRightScheduleTerms.length_ u
def total:=PermissionRightDensePorts.total aa cc ww
def length_:=total.times bits
def program:=PermissionRightDensePorts.program wire aa cc ww bits (.constant 0)
def M:=mass (lambda (n+F.length) (occ F))
def width_:=131072*(PermissionIndexedFile.width n F.length+9)
def geometry:=PermissionBareRecordTable.fields (width_ F) (PermissionRightDensePorts.location (k:=k F) (space F)) (M F)

theorem numbers:
    wire.eval (env F)=occ F ∧ aa.eval (env F)=A (k F) ∧ cc.eval (env F)=C (b F) ∧
    ww.eval (env F)=L (k F) ∧ bits.eval (env F)=width_ F ∧ count (k F) (b F)=M F:=by
  let s:=n+F.length;let p:=occ F;let v:=env F
  have eq:k F+2=lengthExp s p:=Nat.sub_add_cancel (mesh s p).1
  have scale:=PermissionRightScheduleTerms.values u v s p rfl
  have tot:=seat_mass (lambda s p) (lengthExp s p) (mesh s p).2.2
  rw [←eq] at tot
  have num_:count (k F) (b F)=M F:=by
    have card:=Fintype.card_congr (seatEquiv (k F) (b F));rw [Fintype.card_fin] at card
    exact card.symm.trans (by rw [eq];exact seat_mass _ _ (mesh s p).2.2)
  exact ⟨rfl,scale.2.1.trans (congrArg (64^·) eq.symm),scale.2.2,scale.1.trans (congrArg (2^·) eq.symm),Term.times_value ..,num_⟩

theorem occurrences (three:∀c∈F,c.length≤3):h F≤3*F.length:=by
  rw [show h F=PermissionDiagonalOrder.total F from PermissionDiagonalOrder.measured F]
  induction F with
  | nil=>exact le_rfl
  | cons c F ih=>
    have C:=three c List.mem_cons_self
    have tail:=ih (fun r hr=>three r (List.mem_cons_of_mem _ hr))
    change c.length+PermissionDiagonalOrder.total F≤3*(F.length+1);omega

theorem compact (three:∀c∈F,c.length≤3):M F≤2^(width_ F):=by
  let s:=n+F.length;let p:=occ F;let W:=PermissionIndexedFile.width n F.length
  have room_:n+F.length+1≤2^W:=Nat.le_pow_clog (by decide) _
  have count_:p≤3*F.length:=occurrences F three
  have bound:64*input s p≤2^(W+9):=by
    rw [pow_add,show 2^9=512 by decide];dsimp only [input,s];omega
  have fact:depth s p≤W+9:=(Nat.clog_le_iff_le_pow (by decide)).mpr bound
  have low:mass (lambda s p)≤2^(lambda s p):=by have H:=(PermissionUniversalSchedule.original s p).2.1;unfold mass;omega
  exact low.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 131072 fact))

theorem computed (three:∀c∈F,c.length≤3):
    view (rows 0 (memory (write F)) (program.rows (env F))) 0 (length_.eval (env F))=geometry F:=by
  obtain ⟨hs,as_,cs,ws,bs,size_⟩:=numbers F
  have cp:0<C (b F):=by unfold b PermissionUniversalSchedule.copies C;positivity
  have real:=PermissionRightDensePorts.computed wire aa cc ww bits (.constant 0) (env F) (memory (write F))
    (space F) hs as_ cs ws cp (by rw [size_,bs];exact compact F three)
  have n_:length_.eval (env F)=M F*width_ F:=by
    simp only [length_,total,PermissionRightDensePorts.total,Term.times_value,as_,cs,ws,bs];exact congrArg (·*width_ F) size_
  have bytes_:(geometry F).length=M F*width_ F:=PermissionBareRecordTable.field_count ..
  rw [n_,←bytes_];simpa only [bs,size_] using real.1

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun l=>A*(l+1)^e) ∧ ∀(n:ℕ) (F:CNF (Fin n)),n≤(write F).length →
      (∀c∈F,c.length≤3) → Fields.bits (f (Fields.word (write F)))=geometry F:=by
  obtain ⟨D,o,f,A,e,time,out⟩:=PermissionRightBareSlice.ordinary program (.constant 0) length_
  exact ⟨D,o,f,A,e,time,fun n F small where_=>(out n F small).trans (computed F where_)⟩

#print axioms ordinary
#print axioms compact
end
end Paper7.PermissionRightBareGeometry
