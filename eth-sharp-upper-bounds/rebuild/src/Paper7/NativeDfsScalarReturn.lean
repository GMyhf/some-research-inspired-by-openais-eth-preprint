import Paper7.NativeDfsRawParameterFields
import Paper7.NativeDfsRootCoordinates
import Paper7.NativePhysicalStreamFile
/-! Return every original base-ring coefficient in increasing V
order and little-endian bit order. The physical program skips the
extra U coordinates of the auxiliary extension. -/
namespace Paper7.NativeDfsLeaf.ReturnWord
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.Stream NativeBinary
open PermissionCoordinateInput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def bounds:Term 3:=((Term.var 0).plus (.var 1)).plus (.constant 1)
def extent:Term 3:=((Term.var 1).times (.var 2)).times (.var 0)
def window:Term 4:=(Term.var (k:=3) 0).up.times (index.times (Term.var (k:=3) 2).up)
def script:Plan 3:=times (.var 1) (interval window (Term.var (k:=3) 0).up)

theorem written (w ell e:ℕ) (x:ℕ→ℕ→FinitePrecision.Word w) (pos:0<e):
    let v:Fin 3→ℕ:=![w,ell,e];let xs:=xBlock w ell e x
    text_ (bounds.eval v) (memory xs) (extent.eval v) script v=words w ell (fun j=>x j 0):=by
  let v:Fin 3→ℕ:=![w,ell,e];let xs:=xBlock w ell e x;let m:=memory xs
  let U:=w+ell+1;let C:=ell*e*w
  have cap:extent.eval v=C:=by rw [extent,Term.times_value,Term.times_value];rfl
  change text_ U m (extent.eval v) script v=_
  rw [cap,script,repeat_ _ _ _ _ _ _ (show ell≤U by dsimp [U];omega),words]
  apply List.flatMap_congr;intro j hj
  have inside:j<ell:=List.mem_range.mp hj
  let v':=extend v j
  have loc:window.eval v'=w*(j*e):=by rw [window,Term.times_value,Term.times_value,Term.lifted,index_value,Term.lifted];rfl
  have size_:(Term.var (k:=3) 0).up.eval v'=w:=Term.lifted .. 
  have rank:j*e<ell*e:=Nat.mul_lt_mul_of_pos_right inside pos
  have room:w*(j*e)+w≤C:=by change _≤(ell*e)*w;rw [Nat.mul_comm (ell*e),←Nat.mul_succ];exact Nat.mul_le_mul_left _ rank
  have out:=interval_ window (Term.var (k:=3) 0).up U v' m C (size_ ▸ (show w≤U by dsimp [U];omega)) (by rw [loc,size_];exact room)
  rw [loc,size_] at out
  have value:=PermissionCoordinateInput.field w (ell*e) 0 (j*e) (fun a=>x (a/e) (a%e)) m rank (memory_view xs)
  have row: j*e/e=j ∧ j*e%e=0:=by simpa only [Nat.add_zero] using PermissionCoordinateInput.digits j 0 e pos
  dsimp only at value
  rw [Nat.zero_add,row.1,row.2] at value
  exact out.trans value

theorem ordinary {α:Type u} (src:α→Word) (w ell e:α→ℕ) (x:(i:α)→ℕ→ℕ→FinitePrecision.Word (w i))
  (W:Prints src (fun i=>tally (w i))) (L:Prints src (fun i=>tally (ell i))) (E:Prints src (fun i=>tally (e i)))
  (block_:Prints src (fun i=>xBlock (w i) (ell i) (e i) (x i))) (nz:∀i,0<e i):
    Prints src (fun i=>words (w i) (ell i) (fun r=>x i r 0)):=by
  let v:=fun i=>![w i,ell i,e i]
  have params (j:Fin 3):Prints src (fun i=>tally (v i j)):=by fin_cases j;exact W;exact L;exact E
  have ask:=Files.frame src (by decide:3≤252) v _ params block_
  obtain ⟨D,o,F,A,b,clk,pr⟩:=physical (by decide:3≤252) (.empty:Family 3) script bounds extent
  apply ask.raw clk;intro i
  have work:=pr (v i) (xBlock (w i) (ell i) (e i) (x i)) (show 0<bounds.eval (v i) from Nat.zero_lt_succ _)
  exact work.trans (written _ _ _ (x i) (nz i))
end Paper7.NativeDfsLeaf.ReturnWord
#print axioms Paper7.NativeDfsLeaf.ReturnWord.ordinary
