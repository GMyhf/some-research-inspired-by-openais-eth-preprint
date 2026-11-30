import Paper7.WordClassPhysicalDivisionFile
import Paper7.WordClassBanks
import Paper7.AL2IndexedDispatch

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

def code : Opcode→Fin 10
  | .copy=>0 | .truth=>1 | .literal=>2 | .add=>3 | .sub=>4
  | .mul=>5 | .compare=>6 | .resize=>7 | .inverse=>8 | .divide=>9
theorem tag_code (o:Opcode):tag (code o).val=o:=by cases o <;> rfl

def dispatch {α:Type} {s:α→W} (op:α→Opcode) (out:Opcode→α→W)
    (index:Num s (fun a=>(code (op a)).val)) (fixed:∀o,Prints s (out o)) :
    Prints s (fun a=>out (op a) a) := by
  let score:=fun i:Fin 10=>out (tag i.val)
  let domain:=fun (_:Fin 10)=>s
  have table:=EffectivePrecision.Indexed.finite_file 10 domain score (fun i=>fixed (tag i.val))
  let entry:=fun a=>(code (op a),a)
  have inp:Prints s (EffectivePrecision.Indexed.tagged domain∘entry):=
    ((index.append (constant s [false])).append (copy s)).congr (fun _=>rfl)
  apply (inp.then_ (table.reindex entry)).congr
  intro a;change out (tag (code (op a)).val) a=out (op a) a;rw [tag_code]

def normalized (n:ℕ) (positive:0<n) (ls:List ℕ) (w:ℕ) :=
  List.ofFn (fun j:Fin w=>(ref n (ls[j.val]?.getD 0) positive).val)

def rowRecord (P n:ℕ) (positive:0<n) (d:OpRow) : W :=
  let w:=min d.width P
  pair (tally (code (tag d.opcode)).val) (pair (tally w) (pair (tally (min d.targetWidth P))
    (pair d.literal (pair (names (normalized n positive d.left w)) (pair (names (normalized n positive d.right w))
      (pair (tally (ref n (d.left[0]?.getD 0) positive).val) (tally (ref n (d.right[0]?.getD 0) positive).val)))))))

structure Call where
  P : ℕ
  state : Values
  row : OpRow

namespace Call

def w (c:Call):=min c.row.width c.P
def k (c:Call):=min c.row.targetWidth c.P
def bank (c:Call) (j:Fin c.state.slots):=c.state.data[j]
def left (c:Call):WordSimulation.Word c.w:=c.bank ∘ pin (wires c.state.nonempty c.row.left c.w)
def right (c:Call):WordSimulation.Word c.w:=c.bank ∘ pin (wires c.state.nonempty c.row.right c.w)
def left0 (c:Call):=c.bank (ref _ (c.row.left[0]?.getD 0) c.state.nonempty)
def right0 (c:Call):=c.bank (ref _ (c.row.right[0]?.getD 0) c.state.nonempty)
def source (c:Call):=pair (rowRecord c.P c.state.slots c.state.nonempty c.row) (List.ofFn c.bank)
def answer (o:Opcode) (c:Call):=List.ofFn (rowValue c.P c.state.nonempty c.row o c.bank)

theorem normalized_reads (ls:List ℕ) (n:ℕ) (p:0<n) (w:ℕ) (a:Fin n→Bool) :
    (normalized n p ls w).map (fun j=>(List.ofFn a)[j]?.getD false)=List.ofFn (a ∘ pin (wires p ls w)) := by
  apply List.ext_getElem
  · simp [normalized]
  · intro i h h'
    simp [normalized,pin,wires]

structure Loaded where
  op : Num source (fun c=>(code (tag c.row.opcode)).val)
  width : Num source w
  target : Num source k
  table : Prints source (fun c=>c.row.literal)
  L : Prints source (fun c=>List.ofFn c.left)
  R : Prints source (fun c=>List.ofFn c.right)
  a : Flag source left0
  b : Flag source right0

theorem fields : Loaded := by
  let all_:=copy source
  let rec_:=all_.first
  let bank_:=all_.second
  have left_:=gather rec_.second.second.second.second.first bank_
  have right_:=gather rec_.second.second.second.second.second.first bank_
  have a_:=at_bit bank_ rec_.second.second.second.second.second.second.first
  have b_:=at_bit bank_ rec_.second.second.second.second.second.second.second
  refine ⟨rec_.first,rec_.second.first,rec_.second.second.first,rec_.second.second.second.first,?_,?_,?_,?_⟩
  · exact left_.congr (fun c=>normalized_reads ..)
  · exact right_.congr (fun c=>normalized_reads ..)
  · apply a_.congr;intro c;simp [left0]
  · apply b_.congr;intro c;simp [right0]

theorem table_bit {α:Type} {s:α→W} {tab:α→W} {l r:α→Bool}
    (physical:Prints s tab) (l_:Flag s l) (r_:Flag s r) : Flag s (fun a=>selection (tab a) (l a) (r a)) := by
  have entry (i:ℕ):Flag s (fun a=>(tab a)[i]?.getD false):=at_bit physical (constant s (tally i))
  have low:=NativeDfsLeaf.MaskFile.choose r_ (entry 1) (entry 0)
  have high:=NativeDfsLeaf.MaskFile.choose r_ (entry 3) (entry 2)
  apply (NativeDfsLeaf.MaskFile.choose l_ high low).congr
  intro a;cases h:l a <;> cases z:r a <;> simp [h,z,selection]

end Call
end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.Call.fields
