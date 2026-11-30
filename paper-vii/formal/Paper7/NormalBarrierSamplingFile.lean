import Paper7.NormalBarrierSamplingBudget
import Paper7.GenericNativeFileMap

/-! A single real multitape transducer scans the supplied fair-bit
words, retains the first nonzero word, and emits an empty failure
record when all attempts are zero.  The outer map reads each original
coordinate's independent attempt file. -/
noncomputable section
namespace Paper7.NormalBarrier.Sampling.File
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical QuotientRecovery CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

def ones (x : Word) : Word := x.flatMap (fun b=>if b then [true] else [])
def select : List Word→Word
  | []=>[]
  | x::xs=>if true∈x then x else select xs

theorem zero (x : Word) : (ones x).length=0 ↔ true∉x := by
  induction x with
  | nil=>simp [ones]
  | cons b x ih=>
    cases b with
    | false=>change (ones x).length=0 ↔ true∉false::x;simpa using ih
    | true=>simp [ones]

theorem returned (xs : List Word) : select xs=[] ∨ select xs∈xs := by
  induction xs with
  | nil=>exact Or.inl rfl
  | cons x xs ih=>
    rw [select];split_ifs with h
    · exact Or.inr List.mem_cons_self
    · rcases ih with nil_|mem_
      · exact Or.inl nil_
      · exact Or.inr (List.mem_cons_of_mem _ mem_)

theorem nonempty (xs : List Word) : select xs≠[] → true∈select xs := by
  induction xs with
  | nil=>simp [select]
  | cons x xs ih=>
    rw [select];split_ifs with h
    · exact fun _=>h
    · exact ih

theorem append (xs ys : List Word) : select (xs++ys)=if select xs=[] then select ys else select xs := by
  induction xs with
  | nil=>simp [select]
  | cons x xs ih=>
    simp only [List.cons_append,select]
    by_cases h:true∈x
    · have nz:x≠[]:=by intro e;subst x;simp at h
      rw [if_pos h,if_pos h,if_neg nz]
    · rw [if_neg h,if_neg h,ih]

def acc (xs : List Word) (j : ℕ) := select (xs.take j)

theorem step : Computes (FoldFiles.ask id acc) (FoldFiles.got id acc) := by
  let s:=FoldFiles.ask id acc
  let p:=copy s
  have filtered : Prints s (fun z=>ones (z.1[z.2])) :=
    p.first.then_ (substitute _ (fun b=>if b then [true] else []))
  have fresh : Prints s (fun z=>if true∈z.1[z.2] then z.1[z.2] else []) := by
    apply (filtered.ifEmpty (constant s []) p.first).congr
    intro z;simp only [zero,ite_not];rfl
  apply (p.second.ifEmpty fresh p.second).computes.congr
  intro z
  change (if (acc z.1 z.2.val).length=0 then _ else _)=acc z.1 (z.2.val+1)
  simp only [List.length_eq_zero_iff]
  unfold acc
  have lt:z.2.val<z.1.length:=z.2.isLt
  rw [List.take_succ_eq_append_getElem lt,append]
  congr 1

theorem ordinary : Prints FoldFiles.frames select := by
  have start : Prints FoldFiles.frames (FoldFiles.base id acc) :=
    (copy FoldFiles.frames).both (constant _ [])
  have bound (xs : List Word) (j : ℕ) (_:j≤xs.length) :
      (acc xs j).length≤1*((FoldFiles.base id acc xs).length+1)^1 := by
    have actual: (acc xs j).length≤(FoldFiles.frames xs).length := by
      rcases returned (xs.take j) with h|h
      · simp [acc,h]
      · exact Addresses.cell_bound (List.mem_of_mem_take h)
    simp only [FoldFiles.base,id_eq,NativeDfsLeaf.Product.pair_size,pow_one,one_mul]
    omega
  apply (start.then_ (Capped.totalize (FoldFiles.polynomial id acc step 1 1 bound))).congr
  intro xs;simp [acc]

theorem independent : Prints (fun rows : List (List Word)=>
      pair [] (FoldFiles.frames (rows.map FoldFiles.frames)))
    (fun rows=>FoldFiles.frames (rows.map select)) := by
  have worker : Prints (GenericNative.FileMap.request (fun _ : List (List Word)=>[]) id FoldFiles.frames)
      (fun p=>select (p.1[p.2])) := (copy _).second.then_
        (ordinary.reindex (fun p : GenericNative.FileMap.At (id : List (List Word)→List (List Word))=>p.1[p.2]))
  apply (GenericNative.FileMap.map_file (fun _ : List (List Word)=>[]) id FoldFiles.frames _ worker).congr
  intro rows
  apply congrArg FoldFiles.frames
  apply List.ext_getElem
  · simp
  · intro i hi hj;simp

end Paper7.NormalBarrier.Sampling.File
#print axioms Paper7.NormalBarrier.Sampling.File.ordinary
#print axioms Paper7.NormalBarrier.Sampling.File.independent
