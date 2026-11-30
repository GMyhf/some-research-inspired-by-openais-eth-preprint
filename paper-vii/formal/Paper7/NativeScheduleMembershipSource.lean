import Paper7.NativeScheduleMembershipTransport
import Paper7.WordClassPhysicalLists

/-! The original public schedule, branch width and explicit port numbering
generate the mask on an ordinary machine. No answers concerning the represented
function or its membership are stored in the declaration. -/
noncomputable section
namespace Paper7.NativeScheduleMembership.Physical
open NativeRecognition NativeBoolean NativeDfsControl NativeDfsControl.Files
open NativeValueOracle WordClass.Physical NormalBarrier.QuotientRecovery
open AtomicProgram AtomicHistory FinitePrecision
attribute [local irreducible] Prints

structure Source where
  words : ℕ
  width : Fin words→ℕ
  n : ℕ
  ports : Fin n≃Bit width
  ops : List Op
  valid : Valid (Evaluation.base n) ops
  L : List ℕ
  c : ℕ

def phases (L : List ℕ) : Files.Word := L.flatMap (fun d=>tally d++[false])
def Source.position (z : Source) := List.ofFn (fun i=>idx (z.ports i))
def Source.threshold (z : Source) := z.L.sum+max 1 z.c
def Source.target (z : Source) : Question :=
  ⟨z.n,z.ops,z.valid,fun j=>decide (idx (z.ports j)<z.threshold)⟩
def Source.header (z : Source) := pair (phases z.L) (tally z.c)
def Source.file (z : Source) := pair z.header (pair (names z.position) (CircuitFile z.target.desc))
def Source.member (z : Source) := Build z.width z.c Set.univ z.L 1 (originalValue z.target z.ports)

theorem source_exact (z : Source) : z.member ↔ z.target.depends :=
  original_membership z.target z.ports z.L z.c (fun _=>rfl)

theorem keep_ticks (d : ℕ) :
    (tally d).flatMap (fun t=>if t then [true] else [])=tally d := by
  induction d with
  | zero=>rfl
  | succ n ih=>change (List.replicate (n+1) true).flatMap _=List.replicate (n+1) true
               simp only [tally] at ih
               rw [List.replicate_succ,List.flatMap_cons,ih];rfl

theorem phase_sum (L : List ℕ) :
    (phases L).flatMap (fun t=>if t then [true] else [])=tally L.sum := by
  induction L with
  | nil=>rfl
  | cons d ds ih=>
    change ((tally d++[false])++phases ds).flatMap _=tally (d+ds.sum)
    rw [List.flatMap_append,List.flatMap_append,keep_ticks,ih]
    simp only [List.flatMap_cons,List.flatMap_nil,Bool.false_eq_true,if_false,List.append_nil]
    exact (List.replicate_add ..).symm

theorem threshold_file : Prints Source.file (fun z=>tally z.threshold) := by
  let s := Source.file
  have ph : Prints s (fun z=>phases z.L) := (copy s).first.first
  have c : Prints s (fun z=>tally z.c) := (copy s).first.second
  have tot := (ph.then_ (substitute _ (fun t=>if t then [true] else []))).congr (fun a=>phase_sum a.L)
  have one : Prints s (fun z=>tally (max 1 z.c)) := by
    apply (c.ifEmpty (constant s [true]) c).congr
    intro z
    cases h : z.c with
    | zero=>rfl
    | succ n=>simp [tally]
  exact tot.tallyAdd one

theorem original_file : Prints Source.file (Question.file ∘ Source.target) := by
  let s := Source.file
  let p := Source.position
  have pos : Prints s (fun z=>names (p z)) := (copy s).second.first
  have n : Num s (fun z=>z.n) := (names_length pos).congr (by intro z;simp [p,Source.position])
  let a := indexed s (fun z=>z.n)
  let find (z : At (fun s : Source=>s.n)) : Fin (p z.1).length :=
    ⟨z.2.val,by simp [p,Source.position]⟩
  have old : Prints a (fun z=>s z.1) := (copy a).first
  have cur : Num a (fun z=>(find z).val) := (copy a).second
  have ix := name_at (old.then_ (pos.reindex Sigma.fst)) find cur
  have cap_ := old.then_ (threshold_file.reindex Sigma.fst)
  have vis : Flag a (fun z=>z.1.target.visible z.2) := by
    apply ((ix.both cap_).then_ (lessThan _ _)).congr
    intro z;simp [tally,Source.target,p,Source.position,find]
  have mask := vector s (fun z=>z.n) (fun z=>z.target.visible) n vis
  exact mask.both ((copy s).second.second)

theorem source_bound (z : Source) : z.target.n+z.target.n≤rawCap Source.file z := by
  have count := FoldFiles.length_ (z.position.map tally)
  simp only [List.length_map,Source.position,List.length_ofFn] at count
  change z.n+z.n≤2*(z.file.length+1)^1
  simp only [Source.file,NativeDfsLeaf.Product.pair_size,pow_one,names,Source.position]
  omega

theorem original_upper : Upper Source.file Source.member := by
  obtain ⟨L,upper,equiv⟩ := raw_upper Source.file Source.target original_file source_bound
  exact ⟨L,upper,fun a=>(equiv a).trans (source_exact a).symm⟩

end Paper7.NativeScheduleMembership.Physical
