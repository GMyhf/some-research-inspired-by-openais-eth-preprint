import Paper7.OrdinaryMenuPermissionSigns
import Paper7.GlobalParityHostBounds

/-! All vertex orders use the same ordinary printer. Its input is the
vertex count and the physical permission signs. It reads the existing
sign records to obtain the multiplicity; this permits the literal
real-logarithmic copy count at every vertex order. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.PermissionPresentation
open PermissionDimensions PermanentEncoding OrdinaryPermissions
open HCSwitch (loopless)
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open DNNF.Explicit.PinnedFile GlobalParityCompleteHost
open scoped Classical
attribute [local irreducible] Prints Computes GlobalParityCompleteHost.form GlobalParityCompleteHost.encoded GlobalParitySignedHost.raw HCPermissions.immutable

def body : ReadPlan 3 :=
  GlobalParityDimensionPlan.measure dim
    (script dim.up index (index (k:=2)).up (len.up.plus (.constant 1)) len.up)
def program : Source 1 :=
  combine (only (Static.constant lengthTerm true)) (enumerate body).asSource

namespace Job
abbrev spin (p : Job) := p.signs
abbrev formula (p : Job) := form p.d (Nat.clog 2 (p.d+1)) p.k p.signs
def output (p : Job) : Files.Word := PermissionIndexedFile.write p.formula

theorem emits (p : Job) : Raw.original program (Fields.word p.medium) = p.output := by
  let x := Fields.word p.medium
  let v := env (p.d+1) p.k
  let m := GlobalParityBareSigns.ram x
  have xl : x.1 = size (p.d+1) p.k := p.medium_length
  have d_ : dim.eval v = p.d+1 := by simp only [v,env,dim,Term.lifted,index_value]
  have s_ : len.eval v = x.1 := by
    simp only [v,env,len,Term.lifted]
    exact xl.symm
  have head : Raw.original program x = body.bits v m := by
    rw [program,GlobalParityBareSigns.with_seed]
    change (enumerate body).bits (fun _ : Fin 1=>x.1) m=_
    rw [show (fun _ : Fin 1 => x.1) = (fun _ => size (p.d+1) p.k) from funext (fun _=>xl)]
    exact recovered body (p.d+1) p.k m (Nat.succ_pos p.d)
  apply head.trans
  rw [body,GlobalParityDimensionPlan.measured _ _ _ _ (d_ ▸ Nat.succ_pos p.d)]
  let w := extend v (Nat.clog 2 (dim.eval v))
  have d' : dim.up.eval w = p.d+1 := (Term.lifted ..).trans d_
  have w' : (index (k:=3)).eval w = Nat.clog 2 (p.d+1) := (index_value ..).trans (congrArg _ d_)
  have k' : (index (k:=2)).up.eval w = p.k := by
    simp only [w,v,env,Term.lifted,index_value]
  have c := GlobalParityBareSigns.cells x
  apply GlobalParitySignedBinary.inner dim.up index (index (k:=2)).up
    (len.up.plus (.constant 1)) len.up w m p.d (Nat.clog 2 (p.d+1)) p.k p.signs d' w' k'
  · exact p.actual_cell
  · change m (len.up.eval w+1 : ℕ)=false
    rw [Term.lifted,s_];exact c.2.1
  · rw [Term.lifted,s_];exact c.1

theorem original_file : Prints source output := by
  obtain ⟨A,e,clock⟩ := Raw.files program
  have render : Prints medium output := by
    unfold Prints
    exact ⟨Raw.machine program, Raw.port program, fun x=>Fields.word (Raw.original program x),
      A,e,clock,fun p=>congrArg Fields.word p.emits⟩
  exact copied.then_ render

def neg (p : Job) (e : Edge (loopless (p.d+1))) := p.signs (.inl e)
def pos (p : Job) (e : Edge (loopless (p.d+1))) (i : Fin p.k) := p.signs (.inr (e,i))
theorem split (p : Job) : bits p.neg p.pos = p.signs := by funext i; cases i <;> rfl

theorem original_count (p : Job) :
    Nat.card (model p.formula) = Nat.card (model (HCPermissions.immutable (loopless (p.d+1)) 0 p.signs)) := by
  change Nat.card (model (form p.d (GlobalParitySignedModels.w p.d) p.k p.signs)) = _
  rw [←p.split]
  exact Nat.card_congr (GlobalParitySignedModels.models p.d p.k p.neg p.pos)

end Job

abbrev Original := (d : ℕ) × (Pins (d+1) (PhysicalCells.printedK (d+1)) → Bool)
def literal (p : Original) : Job := ⟨p.1,PhysicalCells.printedK (p.1+1),p.2⟩
theorem all_orders : Prints (Job.source ∘ literal) (Job.output ∘ literal) :=
  Job.original_file.reindex literal

end Paper7.OrdinaryMenuPublic.PermissionPresentation
#print axioms Paper7.OrdinaryMenuPublic.PermissionPresentation.Job.original_count
#print axioms Paper7.OrdinaryMenuPublic.PermissionPresentation.all_orders
