import Paper7.CircuitOracleGateLimits
import Paper7.CircuitOracleDerived

/-! Canonical same-oracle SAT and count-bit addresses for all complete
original DAGs with explicitly bounded witness width. The expense uses
the full tagged payload length, also for a count digit. -/

namespace Paper7.CircuitLanguages.Relativized.CircuitScheme
open Hidden Gates

structure Item where
  w : ℕ
  circuit : Circuit w
  digit : Option ℕ

def Item.word (i : Item) : Word := match i.digit with
  | none => false::File.write i.circuit
  | some j => true::(Fields.natField j++File.write i.circuit)

def label : Word→Option (Option ℕ×Word)
  | [] => none
  | false::s => some (none,s)
  | true::s => do
    let (j,t) ← Fields.readNat s
    return (some j,t)

theorem item_label (i : Item) : label i.word=some (i.digit,File.write i.circuit) := by
  cases i with
  | mk w c d => cases d <;> simp [Item.word,label,Fields.read_field]

theorem file_size (i : Item) : (File.write i.circuit).length ≤ i.word.length := by
  cases i with
  | mk w c d => cases d <;> simp [Item.word]; omega

def checked (z : Word) (i : Item) : Option Item :=
  if i.word=z ∧ i.w≤(File.write i.circuit).length then some i else none

def load (z : Word) : Option Item := do
  let (d,s) ← label z
  let c ← File.read s
  checked z ⟨c.1,c.2,d⟩

theorem load_item (i : Item) (normalized : i.w≤(File.write i.circuit).length) :
    load i.word=some i := by
  rw [load,item_label]
  change (File.read (File.write i.circuit)).bind (fun c => checked i.word ⟨c.1,c.2,i.digit⟩)=some i
  rw [File.read_exact]
  change checked i.word i=some i
  simp [checked,normalized]

theorem checked_result (z : Word) (i : Item) (found : load z=some i) :
    i.word=z ∧ i.w≤(File.write i.circuit).length := by
  unfold load at found
  cases h : label z with
  | none => simp [h] at found
  | some p =>
    obtain ⟨d,s⟩ := p
    cases v : File.read s with
    | none => simp [h,v] at found
    | some c =>
      rw [h] at found
      change (File.read s).bind (fun c => checked z ⟨c.1,c.2,d⟩)=some i at found
      rw [v] at found
      change checked z ⟨c.1,c.2,d⟩=some i at found
      unfold checked at found
      split at found
      · next ok => cases found; exact ok
      · contradiction

def width (z : Word) := ((load z).map Item.w).getD 0

def pad (e : ℕ→ℕ) (z : Word) := (z.length+2)^2*2^(e (width z))

theorem room (e : ℕ→ℕ) (z : Word) : 2*z.length+2≤pad e z := by
  have step := Nat.mul_le_mul_left ((z.length+2)^2) (show 1≤2^(e (width z)) from Nat.one_le_two_pow)
  unfold pad
  nlinarith only [step]

def allInputs (i : Item) := List.finRange (2^i.w)
def bitTree (i : Item) := (total i.circuit (allInputs i)).bind (fun r => .done (Payload.select i.digit r))

def body (e : ℕ→ℕ) (z : Word) : Tree {a : Word // a.length<pad e z} Bool := match load z with
  | none => .done false
  | some i => Payload.restrict (pad e z) (bitTree i)

def scheme (e : ℕ→ℕ) : Scheme := ⟨pad e,room e,body e⟩

theorem lengths (i : Item) (cap : ℕ) (fit : (File.write i.circuit).length≤cap) :
    TreeSub.All (fun a : Word => a.length≤cap) (bitTree i) :=
  TreeSub.bind_all _ _ _ (File.total_lengths _ _ _ fit) (fun _ => trivial)

theorem source (e : ℕ→ℕ) (r : Raw→Bool) (i : Item) (normalized : i.w≤(File.write i.circuit).length) :
    let P := scheme e
    let A := P.oracle r
    A (derived P.pad i.word)=Payload.select i.digit
      (((allInputs i).map (fun a => (i.circuit.value A ((ExposedDigit.bitWord i.w).symm a)).toNat)).sum) := by
  dsimp only
  rw [(scheme e).derived_bit]
  change Tree.value _ (body e i.word)=_
  rw [body,load_item _ normalized]
  have big := room e i.word
  have fit := file_size i
  have correct := lengths i (pad e i.word-1) (by omega)
  have same : (fun a : Word => a.length≤pad e i.word-1)=(fun a : Word => a.length<pad e i.word) := by
    funext a; apply propext; omega
  rw [same] at correct
  have eval := Payload.restrict_value _ (bitTree i) ((scheme e).oracle r) correct
  apply eval.trans
  rw [bitTree,(Tree.bind_exact ..).1]
  exact congrArg (Payload.select i.digit) (sum_value ..)

theorem body_depth (i : Item) : Depth.bound (bitTree i)≤2^i.w*(File.write i.circuit).length := by
  have z := Depth.bind (total i.circuit (allInputs i)) (fun r => .done (Payload.select i.digit r)) 0 (fun _ => le_rfl)
  have run := sum_depth i.circuit (allInputs i)
  simp only [allInputs,List.length_finRange] at run
  exact z.trans ((by simpa using run : _+0≤2^i.w*i.circuit.gates).trans
    (Nat.mul_le_mul_left _ (File.count_fit _)))

end Paper7.CircuitLanguages.Relativized.CircuitScheme
#print axioms Paper7.CircuitLanguages.Relativized.CircuitScheme.source
#print axioms Paper7.CircuitLanguages.Relativized.CircuitScheme.body_depth
