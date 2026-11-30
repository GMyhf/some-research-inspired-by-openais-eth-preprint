import Paper7.DNNFOriginalPublicBagEmission
import Paper7.WordMultiTapeCounterRawStream

/-! A single finite input file supplies the two unary widths and the
bare grammar stream. The first scan physically measures the original
bit file. The second scan retains source and destination cursors. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call
open OrdinarySource DefinitionalCNF

inductive Item where
  | digit | slot | token (t : Geometry.Token)
  deriving DecidableEq

def file (a w : ℕ) (ts : List Geometry.Token):=List.replicate a Item.digit++List.replicate w Item.slot++ts.map Item.token

def number : Option Item→Fin 256
  | none=>0 | some .digit=>1 | some .slot=>2
  | some (.token (.single false))=>3 | some (.token (.single true))=>4
  | some (.token (.pair false))=>5 | some (.token (.pair true))=>6
  | some (.token (.word false))=>7 | some (.token (.word true))=>8
def decode (v : Fin 256) : Option Item:=match v.val with
  | 1=>some .digit | 2=>some .slot | 3=>some (.token (.single false)) | 4=>some (.token (.single true))
  | 5=>some (.token (.pair false)) | 6=>some (.token (.pair true)) | 7=>some (.token (.word false)) | 8=>some (.token (.word true)) | _=>none
def alphabet : Streaming.Alphabet (Option Item) 8:=Geometry.number number decode (by
  intro x;cases x with
  | none=>rfl
  | some x=>cases x with | digit|slot=>rfl | token t=>cases t with | single b|pair b|word b=>cases b <;> rfl)

def enums : List Item:=[.digit,.slot,.token (.single false),.token (.single true),.token (.pair false),.token (.pair true),.token (.word false),.token (.word true)]
theorem exhaustive (x : Item) : x∈enums:=by cases x with | digit|slot=>decide | token t=>cases t with | single b|pair b|word b=>cases b <;> decide

def staticSize (f : Item→Stmt Z k):=(enums.map (fun x=>(f x).size)).sum+1
def controlBits (f : Item→Stmt Z k):=Nat.clog 2 (staticSize f)
theorem sufficient (f : Item→Stmt Z k) (x : Item) : (f x).size<2^controlBits f:=by
  have h : (f x).size∈enums.map (fun x=>(f x).size):=List.mem_map.mpr ⟨x,exhaustive x,rfl⟩
  have low:=List.single_le_sum (fun n _=>Nat.zero_le n) _ h
  exact (Nat.lt_succ_of_le low).trans_le (Nat.le_pow_clog (by decide) _)

def vars (pos base a w q x active : ℕ) : Fin 9→ℕ:=![pos,base,a,w,q,x,active,0,0]
def small (pos base a w q x active : ℕ) (out : List RecordSource.Sym) : Store RecordSource.Sym 9:=⟨vars pos base a w q x active,out⟩
def bank (pos base a w q x active : ℕ) (out : List RecordSource.Sym):=pack (vars pos base a w q x active) (emptyStore (h:=33) out)
def outer (c : Stmt RecordSource.Sym 9):=Stmt.Placement.rename (parentBank 9 33) c

theorem zero : Fold.Replay.zero RecordSource.Sym 43=bank 0 0 0 0 0 0 0 []:=by
  apply Store.extensional
  · intro i
    have lim:=pack_limit (vars 0 0 0 0 0 0 0) ([]:List RecordSource.Sym) 33 0 (fun j=>by fin_cases j <;> decide) i
    exact (Nat.eq_zero_of_le_zero lim).symm
  · rfl

def part (a : ℕ) : Geometry.Token→ℕ | .single _=>1 | .pair _=>2 | .word false=>a+1 | .word true=>a+2

theorem part_length (a : ℕ) (t : Geometry.Token) : (Geometry.expand a t).length=part a t:=by
  cases t with
  | single|pair=>rfl
  | word b=>cases b <;> simp [Geometry.expand,Geometry.payload,part]

theorem source_length (a : ℕ) (s : Shape V) (F : CNF V) :
    ((Geometry.grammar (erased s) (F.map List.length)).map (part a)).sum=(cells s F a).length := by
  rw [←List.length_map (f:=Geometry.tag),←Geometry.actual]
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left;intro t _;exact (part_length a t).symm

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.source_length
