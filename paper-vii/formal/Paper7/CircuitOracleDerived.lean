import Paper7.CircuitOraclePayload
import Paper7.CircuitOracleSquareRegime

/-! Definition of a single oracle simultaneously serving acceptance
and every exact accepting-branch count digit of all clocked machines.
Each active recursive query is physically shorter than its parent. -/

namespace Paper7.CircuitLanguages.Relativized.Payload
open Hidden

def restrict (limit : ℕ) : Tree Word O→Tree {a : Word // a.length<limit} O
  | .done v => .done v
  | .call q k => if h : q.length<limit then .call ⟨q,h⟩ (fun b => restrict limit (k b)) else restrict limit (k false)

theorem restrict_value (limit : ℕ) (q : Tree Word O) (answer : Word→Bool) (valid : TreeSub.All (fun a : Word => a.length<limit) q) :
    Tree.value (fun a => answer a.val) (restrict limit q)=Tree.value answer q := by
  induction q with
  | done => rfl
  | call a k ih => rw [restrict,dif_pos valid.1]; exact ih _ (valid.2 _)

def countTree (m : Program) (r : Request) :=
  m.2.2.1.tree 0 (m.2.2.1.main.initial (Fields.word r.x)) (clock m r.x.length)

def outside (growth : ℕ→ℕ) (z : Word) := match load z with
  | none => Tree.done false
  | some (m,r) => (restrict (pad growth z) (countTree m r)).bind (fun n => .done (select r.digit n))

def scheme (growth : ℕ→ℕ) : Scheme where
  pad := pad growth
  enough z := by unfold pad; omega
  body := outside growth

theorem fits (growth : ℕ→ℕ) (m : Program) (d : Option ℕ) (x : Word) :
    TreeSub.All (fun a : Word => a.length<pad growth (request m d x).word) (countTree m (request m d x)) := by
  let r := request m d x
  have cap : clock m x.length<pad growth r.word := by
    dsimp only [pad,work,r]
    rw [loaded]
    dsimp [request]
    omega
  have natural := m.2.2.1.tree_lengths 0 (m.2.2.1.main.initial (Fields.word r.x)) (clock m x.length)
    (pad growth r.word-1) (by omega)
  have congr : (fun a : Word => a.length≤pad growth r.word-1)=(fun a : Word => a.length<pad growth r.word) := by
    funext a
    apply propext
    omega
  rw [congr] at natural
  exact natural

theorem original (growth : ℕ→ℕ) (rawBits : Raw→Bool) (m : Program) (d : Option ℕ) (x : Word) :
    let P := scheme growth
    let A := P.oracle rawBits
    A (derived P.pad (request m d x).word)=
      select d (m.2.2.1.count A 0 (m.2.2.1.main.initial (Fields.word x)) (clock m x.length)) := by
  dsimp only
  rw [(scheme growth).derived_bit]
  change Tree.value _ (outside growth (request m d x).word)=_
  rw [outside,loaded,(Tree.bind_exact ..).1]
  change select d (Tree.value _ (restrict _ (countTree _ _)))=_
  have run := restrict_value _ (countTree m (request m d x)) ((scheme growth).oracle rawBits) (fits growth m d x)
  exact congrArg (select d) (run.trans (m.2.2.1.tree_count _ _ _ _))

theorem accept (growth : ℕ→ℕ) (rawBits : Raw→Bool) (m : Program) (x : Word) :
    let P := scheme growth
    let A := P.oracle rawBits
    A (derived P.pad (request m none x).word)=true ↔
      0<m.2.2.1.count A 0 (m.2.2.1.main.initial (Fields.word x)) (clock m x.length) := by
  dsimp only
  rw [original]
  simp only [select,bne_iff_ne,Nat.pos_iff_ne_zero]

theorem square (m : Packed) (K : ℕ) :
    let g := fun v => 2^Stage.Square.width v
    let P := scheme g
    let R := Stage.Square.regime P (fun z => by change g z.length≤pad g z; unfold pad; omega)
    ∃n,K≤n ∧ ∃i : Fin (2^n),Stage.answerAt P m.2.2 R.full n (Stage.Square.time n) i≠
      Stage.rowValue P R.full n (Stage.Square.width n) i := by
  dsimp only
  exact (Stage.Square.regime _ _).diagonal m K

end Paper7.CircuitLanguages.Relativized.Payload
#print axioms Paper7.CircuitLanguages.Relativized.Payload.original
#print axioms Paper7.CircuitLanguages.Relativized.Payload.square
