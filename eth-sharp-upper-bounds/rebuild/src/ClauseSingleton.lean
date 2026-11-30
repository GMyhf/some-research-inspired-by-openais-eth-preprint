import AffineTestSender
import Paper7.NativeDfsFileSplit

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files

structure Site where
  n : Nat
  v : Fin n

def Site.input (s : Site) := pair (tally s.n) (tally s.v.val)
def Site.singleton (s : Site) := List.replicate s.v.val false ++ true :: List.replicate (s.n-s.v.val-1) false

theorem singleton_width (s : Site) : s.singleton.length=s.n := by
  simp [Site.singleton]
  have := s.v.isLt
  omega

theorem singleton_bit (s : Site) (i : Nat) (h : i<s.singleton.length) :
    s.singleton[i]=decide (i=s.v.val) := by
  change (List.replicate s.v.val false ++ true::List.replicate (s.n-s.v.val-1) false)[i] = _
  by_cases p:i<s.v.val
  · have e : i < (List.replicate s.v.val false).length := by simpa using p
    rw [List.getElem_append_left e]
    simp [show i≠s.v.val by omega]
  · have e : (List.replicate s.v.val false).length ≤ i := by simpa using Nat.le_of_not_gt p
    rw [List.getElem_append_right e]
    simp only [List.length_replicate]
    by_cases a:i=s.v.val
    · simp [a]
    · have q : i - s.v.val ≠ 0 := by omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero q
      simp [hj,a]

theorem singleton_prints : Prints Site.input Site.singleton := by
  let src := Site.input
  have a := copy src
  let t := fun s : Site=>tally s.v.val
  let tail_ := fun s : Site=>tally (s.n-s.v.val-1)
  have split : Prints src (fun s=>pair (t s) (true::tail_ s)) := by
    have b : Prints src (fun s=>pair (t s) (t s++true::tail_ s)) := by
      apply (a.second.both a.first).congr
      intro s
      have len : s.n=s.v.val+1+(s.n-s.v.val-1) := by have := s.v.isLt; omega
      change pair (t s) (List.replicate s.n true) =
        pair (t s) (List.replicate s.v.val true++true::List.replicate (s.n-s.v.val-1) true)
      rw [show
        List.replicate s.v.val true++true::List.replicate (s.n-s.v.val-1) true =
          List.replicate (s.v.val+1+(s.n-s.v.val-1)) true by
        rw [←List.replicate_succ,←List.replicate_add]
        congr 1
        omega]
      rw [←len]
    exact b.then_ (splitAt_ t (fun s=>true::tail_ s) t (fun _=>rfl))
  have tail := split.second.then_ (dropOne (fun _=>true) tail_)
  have h {f : Site→Nat} (p : Prints src (fun s=>tally (f s))) :
      Prints src (fun s=>List.replicate (f s) false) := by
    apply (p.then_ (substitute (fun s=>tally (f s)) (fun _=>[false]))).congr
    intro s
    simp [tally,←List.map_eq_flatMap]
  exact (h split.first).append ((constant src [true]).append (h tail))

#print axioms singleton_width
#print axioms singleton_bit
#print axioms singleton_prints
end SharpETH.GeneralSender.ClauseBank
