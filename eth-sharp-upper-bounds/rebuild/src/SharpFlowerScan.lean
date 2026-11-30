import SharpFlowerCountStep
import PhysicalGreedyBudget

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open ETHSharpOuter.PhysicalGreedy (spent_mono)

def records {n : ℕ} : List (Finset (Fin n))→Word
  | [] => []
  | C::Cs => pair (bits C) (records Cs)

def frame {n : ℕ} (H : Finset (Fin n)) (target width acc : ℕ) (rows : List (Finset (Fin n))) : Word :=
  pair (bits H) (pair (tally target) (pair (mask width acc) (records rows)))

structure Tick where
  a : ScoredRow
  tail_ : List (Finset (Fin a.row.n))

def Tick.input (e : Tick) : Word := false::frame e.a.row.H e.a.target e.a.width e.a.prev (e.a.row.C::e.tail_)
def Tick.result (e : Tick) : ℕ :=
  if e.a.hit then (e.a.prev+1)%2^e.a.width else e.a.prev
def Tick.output (e : Tick) : Word :=
  e.tail_.isEmpty :: frame e.a.row.H e.a.target e.a.width e.result e.tail_

private theorem pair_len (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

theorem scan_step : Prints Tick.input Tick.output := by
  let src := Tick.input
  have raw : Prints src (fun e : Tick=>frame e.a.row.H e.a.target e.a.width e.a.prev (e.a.row.C::e.tail_)) :=
    dropOne (fun _=>false) _
  have parsed : Prints src (fun e : Tick=>pair (bits e.a.row.H)
      (pair (tally e.a.target) (pair (mask e.a.width e.a.prev)
        (pair (bits e.a.row.C) (records e.tail_))))) := raw
  have heart := parsed.first
  have target := parsed.second.first
  have acc := parsed.second.second.first
  have C := parsed.second.second.second.first
  have tail_ := parsed.second.second.second.second
  have args : Prints src (fun e : Tick=>e.a.input) := (heart.both C).both (target.both acc)
  have new_ : Prints src (fun e : Tick=>mask e.a.width e.result) :=
    args.then_ (actual_count_step.reindex Tick.a)
  have flag : Prints src (fun e : Tick=>[e.tail_.isEmpty]) := by
    apply (tail_.ifEmpty (constant _ [true]) (constant _ [false])).congr
    intro e
    cases e.tail_ with
    | nil => rfl
    | cons t ts => simp [records,pair_len]
  exact flag.append (heart.both (target.both (new_.both tail_)))

/-- The physical scan uses only the raw suffix, counted words and one
accumulator, and uses neither a provided match vector nor free popcount. -/
theorem scan_controller :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K k : ℕ, ∀ n (xs : ℕ→Word) (e : ℕ→Tick) (flag : ℕ→Bool),
    flag 0=false → flag n=true →
    (∀ j<n, flag j=false ∧ (e j).input=false::xs j ∧ (e j).output=flag (j+1)::xs (j+1)) →
    let step_ := fun j => A*((e j).input.length+1)^a
    let fixed := K*((xs 0).length+(xs n).length+1)^k
    ∃ u≤fixed+spent xs step_ n,FileCall.Returns Z o (Fields.word (xs 0)) (Fields.word (xs n)) u
      (max fixed (spaceAt xs step_ n)) := by
  obtain ⟨D,d,A,a,clock⟩ := scan_step.returns
  obtain ⟨Z,o,K,k,loop_⟩ := original D d
  refine ⟨Z,o,A,a,K,k,?_⟩
  intro n xs e flag f g legal
  let cap := fun j => A*((e j).input.length+1)^a
  classical
  let T := fun j => (clock (e j)).choose
  have ready : Runs D d n xs T cap flag := by
    refine ⟨f,g,?_⟩
    intro j hj
    obtain ⟨b,src,dst⟩ := legal j hj
    have live : FileCall.Returns D d (Fields.word (e j).input) (Fields.word (e j).output) (T j) (T j) :=
      (clock (e j)).choose_spec.2
    refine ⟨b,?_⟩
    exact congrArg Fields.word src ▸ congrArg Fields.word dst ▸ space_mono live (clock (e j)).choose_spec.1
  obtain ⟨t,ht,out⟩ := loop_ n xs T cap flag ready
  exact ⟨t,ht.trans (Nat.add_le_add_left (spent_mono _ (fun j _=>(clock (e j)).choose_spec.1)) _),out⟩

#print axioms scan_step
#print axioms scan_controller
end ETHSharpOuter.SparseDfs.Flower


