import Paper7.DNNFOriginalPublicRawGrammar
import Paper7.WordMultiTapeCounterSelect
import Paper7.WordMultiTapeCounterAppend

/-! A finite counter transducer consumes one actual raw source bit per
input symbol. Runtime-width payloads use a real countdown, and the
parser's small control head dispatches the existing grammar program. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

inductive Input where | digit | slot | bit (value : Bool) deriving DecidableEq
def file (a w : ℕ) (xs : List Bool):=List.replicate a Input.digit++List.replicate w Input.slot++xs.map Input.bit

def codeInput : Option Input→Fin 256 | none=>0 | some .digit=>1 | some .slot=>2 | some (.bit false)=>3 | some (.bit true)=>4
def decodeInput (n : Fin 256) : Option Input:=match n.val with | 1=>some .digit | 2=>some .slot | 3=>some (.bit false) | 4=>some (.bit true) | _=>none
def alphabet : Streaming.Alphabet (Option Input) 8:=Geometry.number codeInput decodeInput (by intro x;cases x with | none=>rfl | some i=>cases i with | digit|slot=>rfl | bit b=>cases b <;> rfl)
def inputs : List Input:=[.digit,.slot,.bit false,.bit true]
def bits (f : Input→Stmt Z k):=Nat.clog 2 ((inputs.map (fun i=>(f i).size)).sum+1)
theorem fit (f : Input→Stmt Z k) (i : Input) : (f i).size<2^bits f:=by
  have all : i∈inputs:=by cases i with | digit|slot=>decide | bit b=>cases b <;> decide
  have mem : (f i).size∈inputs.map (fun j=>(f j).size):=List.mem_map.mpr ⟨i,all,rfl⟩
  exact (Nat.lt_succ_of_le (List.single_le_sum (fun n _=>Nat.zero_le n) _ mem)).trans_le (Nat.le_pow_clog (by decide) _)

def Mode.index : Mode→ℕ | .tree=>0 | .kind=>1 | .bag=>2 | .formula=>3 | .clause=>4 | .done=>5
def modes : List Mode:=[.tree,.kind,.bag,.formula,.clause,.done]
theorem Mode.in_order (m : Mode) : modes[m.index]?=some m:=by cases m <;> rfl

inductive Skip where | none | name | literal
def Skip.amount (a : ℕ) : Skip→ℕ | .none=>0 | .name=>a | .literal=>a+1

structure Action where
  next : Mode
  emit : Option Geometry.Token
  skip : Skip

def transition : Mode→Bool→Action
  | .tree,true=>⟨.kind,none,.none⟩ | .tree,false=>⟨.formula,some (.single false),.none⟩
  | .kind,b=>⟨if b then .bag else .tree,some (.pair b),.none⟩
  | .bag,true=>⟨.bag,some (.word false),.name⟩ | .bag,false=>⟨.tree,some (.single false),.none⟩
  | .formula,b=>⟨if b then .clause else .done,some (.single b),.none⟩
  | .clause,true=>⟨.clause,some (.word true),.literal⟩ | .clause,false=>⟨.formula,some (.single false),.none⟩
  | .done,_=>⟨.done,none,.none⟩

def params (mode skip a : ℕ) : Fin 4→ℕ:=![mode,skip,a,0]
def small (mode skip a : ℕ) (out : List Z) : Store Z 4:=⟨params mode skip a,out⟩
def running (m : Mode) (skip a : ℕ) (s : Store Z k):=pack (params m.index skip a) s

def setup (t : Action):Stmt Z 4:=.seq (advance 0 t.next.index)
  (match t.skip with | .none=>.skip | .name=>copyAdd 2 1 3 | .literal=>.seq (copyAdd 2 1 3) (.inc 1))

def body (g : Scan.Item→Stmt Z k) (t : Action):Stmt Z (4+k+1):=.seq (Stmt.Placement.rename (parentBank 4 k) (setup t))
  (match t.emit with | none=>.skip | some x=>Stmt.Placement.rename (localBank 4 k) (g (.token x)))

def program (g : Scan.Item→Stmt Z k) : Input→Stmt Z (4+k+1)
  | .digit=>Stmt.Placement.rename (localBank 4 k) (g .digit)
  | .slot=>Stmt.Placement.rename (localBank 4 k) (g .slot)
  | .bit b=>.cond (parent k (1:Fin 4))
    (select (parent k (0:Fin 4)) (modes.map (fun m=>body g (transition m b)))) (.dec (parent k (1:Fin 4)))

def Emission (g : Scan.Item→Stmt Z k) : Option Geometry.Token→Store Z k→ℕ→Store Z k→Prop
  | none,s,n,t=>n=1 ∧ t=s
  | some x,s,n,t=>Does (g (.token x)) s n t

theorem set_mode (m j a t : ℕ) : update (params m j a) 0 t=params t j a:=by funext i;fin_cases i <;> simp [params,update]
theorem set_skip (m j a t : ℕ) : update (params m j a) 1 t=params m t a:=by funext i;fin_cases i <;> simp [params,update]
theorem set_mode' (m j a t : ℕ) (os : List Z): (small m j a os).set 0 t=small t j a os:=by rw [small,Store.set,set_mode];rfl
theorem set_skip' (m j a t : ℕ) (os : List Z): (small m j a os).set 1 t=small m t a os:=by rw [small,Store.set,set_skip];rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.fit
