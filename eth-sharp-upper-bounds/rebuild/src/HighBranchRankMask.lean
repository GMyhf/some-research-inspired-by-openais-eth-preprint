import HighBranchRequest
import Paper7.NativeDfsScatteredFile
import Paper7.NativeDfsLeafMaskFile

namespace SharpETH.HighLaunch
open SharpETH.Compact
open Paper7 Paper7.NativeDfsControl.Files Paper7.NativePhysicalSlots
open NativeHighTerm (mask)
open SharpUpper.Canonical (encodeList)
set_option warningAsError true
set_option autoImplicit false

def flags (q : Query) (i : Fin q.n) : Bool := decide (i∈q.H)

abbrev Width (q : Query) := (slots (flags q)).length

def atHigh (q : Query) (j : Fin (Width q)) : q.H :=
  ⟨physical (flags q) j, of_decide_eq_true (occupied (flags q) j)⟩

def compressed (q : Query) (h : q.H→Bool) (j : Fin (Width q)) : Bool :=
  h (atHigh q j)

def masksSource (q : Query) (h : q.H→Bool) :=
  pair (List.ofFn (flags q)) (List.ofFn (compressed q h))

def tJob (q : Query) (h : q.H→Bool) : Paper7.NativeDfsNetwork.Scatter.Input :=
  ⟨q.n,flags q,compressed q h⟩

def fJob (q : Query) (h : q.H→Bool) : Paper7.NativeDfsNetwork.Scatter.Input :=
  ⟨q.n,flags q,fun j=> !(compressed q h j)⟩

private theorem mapped_at (q : Query) (i : Fin q.n) (yes : i∈q.H) :
    atHigh q (ordinal (flags q) i (decide_eq_true yes)) = ⟨i,yes⟩ :=
  Subtype.ext (occupied_ordinal _ _ _)

private theorem t_eq (q : Query) (h : q.H→Bool) : (tJob q h).out = mask (q.T h) := by
  apply congrArg List.ofFn
  funext i
  change (if u : flags q i=true then compressed q h (ordinal _ i u) else false)
    = decide (i∈q.T h)
  by_cases m : i∈q.H
  · have yes : flags q i=true := decide_eq_true m
    rw [dif_pos yes]
    unfold compressed
    rw [mapped_at q i m]
    cases e:h ⟨i,m⟩ <;> simp [Query.T,m,e]
  · rw [dif_neg (by simp [flags,m])]
    simp [Query.T,m]

private theorem f_eq (q : Query) (h : q.H→Bool) : (fJob q h).out = mask (q.F h) := by
  apply congrArg List.ofFn
  funext i
  change (if u : flags q i=true then !(compressed q h (ordinal _ i u)) else false)
    = decide (i∈q.F h)
  by_cases m : i∈q.H
  · have yes : flags q i=true := decide_eq_true m
    rw [dif_pos yes]
    unfold compressed
    rw [mapped_at q i m]
    cases e:h ⟨i,m⟩ <;> simp [Query.F,Query.T,m,e]
  · rw [dif_neg (by simp [flags,m])]
    simp [Query.F,m]

theorem prints_masks :
    Prints (fun a : Σ q : Query, q.H→Bool => masksSource a.1 a.2)
      (fun a=>pair (mask (a.1.T a.2)) (mask (a.1.F a.2))) := by
  let src := fun a : Σ q : Query, q.H→Bool => masksSource a.1 a.2
  have p := copy src
  have T := (Paper7.NativeDfsNetwork.Scatter.ordinary.reindex
    (fun a : Σ q : Query, q.H→Bool=>tJob a.1 a.2)).congr (fun a=>t_eq a.1 a.2)
  let bits := fun a : Σ q : Query, q.H→Bool=>List.ofFn (compressed a.1 a.2)
  have neg : Prints src (fun a=>List.ofFn (fun j => !(compressed a.1 a.2 j))) := by
    apply (p.second.then_ (substitute bits (fun b=>[!b]))).congr
    intro a
    rw [←List.map_eq_flatMap]
    simp [bits,List.ofFn_eq_map,Function.comp_def]
  have F := ((p.first.both neg).then_ (Paper7.NativeDfsNetwork.Scatter.ordinary.reindex
    (fun a : Σ q : Query, q.H→Bool=>fJob a.1 a.2))).congr (fun a=>f_eq a.1 a.2)
  exact T.both F

def packRank (q : Query) (i : ℕ) : List Bool := Paper7.NativeDfsLeaf.MaskFile.mask (Width q) i

/-- Strict physical counter step; including width zero where a single
assignment is visited before overflow. No unary budget is in the file. -/
theorem advance_rank :
    Prints (fun a : Σ q : Query, Fin (2^(Width q))=>packRank a.1 a.2.val)
      (fun a=>decide (a.2.val+1=2^Width a.1)::packRank a.1 (a.2.val+1)) :=
  Paper7.NativeDfsLeaf.MaskFile.advanced.reindex
    (fun a : Σ q : Query, Fin (2^(Width q))=>⟨Width a.1,a.2.val,a.2.isLt⟩)

#print axioms prints_masks
#print axioms advance_rank
end SharpETH.HighLaunch
