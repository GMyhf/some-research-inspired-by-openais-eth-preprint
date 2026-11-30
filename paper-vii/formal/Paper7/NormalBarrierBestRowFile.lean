import Paper7.NormalBarrierSamplingFile
import Paper7.NormalBarrierBucketFile

/-! A real postprocessor selects a previously returned full bucket
row with maximum population. The candidate rows can all be collected
nonadaptively before this choice is performed. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.BestRowFile
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuotientRecovery
attribute [local irreducible] Prints Computes

structure Record where
  p : ℕ
  bits : Word
def Record.file (a : Record) : Word:=pair (tally a.p) a.bits
def Record.score (a : Record) := (Sampling.File.ones a.bits).length
def choose (old fresh : Record) := if old.score<fresh.score then fresh else old
def best (initial : Record) (rows : List Record) := rows.foldl choose initial

structure Input where
  initial : Record
  rows : List Record
def Input.source (a : Input) : Word:=pair a.initial.file (FoldFiles.frames (a.rows.map Record.file))
def files (a : Input) := a.rows.map Record.file
def selected (a : Input) (j : ℕ) := best a.initial (a.rows.take j)
def state (a : Input) (j : ℕ) := (selected a j).file

theorem best_ok (initial : Record) (rows : List Record) :
    best initial rows∈initial::rows ∧ ∀r∈initial::rows,r.score≤(best initial rows).score := by
  induction rows generalizing initial with
  | nil=>simp [best]
  | cons r rows ih=>
      have h:=ih (choose initial r)
      have pick:choose initial r=initial ∨ choose initial r=r:=by unfold choose;split_ifs <;>simp
      have left:initial.score≤(choose initial r).score:=by unfold choose;split_ifs with yes;exact yes.le;exact le_rfl
      have right:r.score≤(choose initial r).score:=by unfold choose;split_ifs with yes;exact le_rfl;exact Nat.le_of_not_gt yes
      change best (choose initial r) rows∈_ ∧ _
      constructor
      · rcases List.mem_cons.mp h.1 with eq_|member
        · rcases pick with old|fresh
          · rw [eq_,old];simp
          · rw [eq_,fresh];simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · exact left.trans (h.2 _ List.mem_cons_self)
        · rcases List.mem_cons.mp hq with rfl|hq
          · exact right.trans (h.2 _ List.mem_cons_self)
          · exact h.2 _ (List.mem_cons_of_mem _ hq)

theorem selected_step (a : Input) (j : Fin (files a).length) :
    selected a (j.val+1)=choose (selected a j.val) (a.rows[j.val]'(by simpa [files] using j.isLt)) := by
  unfold selected best
  rw [List.take_succ_eq_append_getElem (by simpa [files] using j.isLt),List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem population {α : Type} {src : α→Word} {xs : α→Word} (raw : Prints src xs) :
    Num src (fun a=>(Sampling.File.ones (xs a)).length) :=
  (raw.then_ (substitute _ (fun b=>if b then [true] else []))).length_

theorem step : Computes (FoldFiles.ask files state) (FoldFiles.got files state) := by
  let s:=FoldFiles.ask files state
  have fresh:Prints s (fun a=>(a.1.rows[a.2.val]'(by simpa [files] using a.2.isLt)).file):=
    (copy s).first.congr (fun a=>by simp [files])
  have old:Prints s (fun a=>(selected a.1 a.2.val).file):=(copy s).second
  have cmp:=Capped.totalize (MainUniform.Numbers.lt_ (population old.second).computes (population fresh.second).computes)
  apply (NativeDfsLeaf.MaskFile.choose cmp fresh old).computes.congr
  intro a
  rw [show (FoldFiles.got files state a)= (selected a.1 (a.2.val+1)).file from rfl,selected_step]
  unfold choose
  simp only [Record.score,decide_eq_true_eq]
  split_ifs <;>rfl

theorem ordinary : Prints Input.source (fun a=>(best a.initial a.rows).file) := by
  let s:=Input.source
  have init:Prints s (FoldFiles.base files state):=(copy s).second.both (copy s).first
  have bound (a : Input) (j : ℕ) (_ : j≤(files a).length) :
      (state a j).length≤1*((FoldFiles.base files state a).length+1)^1 := by
    have member: selected a j∈a.initial::a.rows:=by
      rcases List.mem_cons.mp (best_ok a.initial (a.rows.take j)).1 with eq_|inside
      · exact List.mem_cons.mpr (Or.inl eq_)
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_take inside)
    have small : (state a j).length≤a.initial.file.length+(FoldFiles.frames (files a)).length := by
      rcases List.mem_cons.mp member with eq_|inside
      · change (selected a j).file.length≤_;rw [eq_];omega
      · have memfile:(selected a j).file∈files a:=List.mem_map.mpr ⟨_,inside,rfl⟩
        exact (Addresses.cell_bound memfile).trans (Nat.le_add_left _ _)
    change (state a j).length≤1*((pair (FoldFiles.frames (files a)) a.initial.file).length+1)^1
    rw [NativeDfsLeaf.Product.pair_size,pow_one,one_mul]
    omega
  apply (init.then_ (Capped.totalize (FoldFiles.polynomial files state step 1 1 bound))).congr
  intro a
  simp [state,selected,files]

end Paper7.NormalBarrier.Isolation.BestRowFile
#print axioms Paper7.NormalBarrier.Isolation.BestRowFile.best_ok
#print axioms Paper7.NormalBarrier.Isolation.BestRowFile.ordinary
