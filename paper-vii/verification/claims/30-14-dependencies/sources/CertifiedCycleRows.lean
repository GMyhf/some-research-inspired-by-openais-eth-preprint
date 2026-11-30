import FullCloneCertificate

namespace Paper7.DiagonalFrontend.CertifiedCycleRows
open FullCloneCertificate CertifiedCloneOrder

/-- A prefix inspected before the selected copy cannot stop the exact
successor scan. This covers both its next clone and wrap to its root. -/
theorem drop_scan (n e : Nat) (pre post : List Nat) (h : e ∉ pre) :
    ((pre ++ e::post).dropWhile (fun j=>n+j != n+e)).drop 1=post := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    have ne : a≠e := fun eq=>h (eq ▸ List.mem_cons_self)
    have nt : e ∉ pre := fun m=>h (List.mem_cons_of_mem a m)
    have test : (n+a != n+e)=true := by simp [ne]
    simpa only [List.cons_append,List.dropWhile_cons,test,if_true] using ih nt

theorem root_head (n v : Nat) (e : Nat) (xs : List Nat) :
    next n v (e::xs) v=n+e := by
  simp [next]

theorem copy_follow (n v e : Nat) (hv : v<n) (pre post : List Nat) (h : e ∉ pre) :
    next n v (pre++e::post) (n+e) =
      match post with | []=>v | e'::_=>n+e' := by
  have ne : n+e≠v := by omega
  simp only [next,if_neg ne,drop_scan n e pre post h]
  rfl

theorem copy_to_copy (n v e e' : Nat) (hv : v<n) (pre post : List Nat) (h : e ∉ pre) :
    next n v (pre++e::e'::post) (n+e)=n+e' :=
  copy_follow n v e hv pre (e'::post) h

theorem copy_wrap (n v e : Nat) (hv : v<n) (pre : List Nat) (h : e ∉ pre) :
    next n v (pre++[e]) (n+e)=v :=
  copy_follow n v e hv pre [] h

theorem paired_lookup {A B : Type} (f g : A→B) (l : List A)
    (i : Nat) (x : A) (hit : l[i]?=some x) :
    (l.flatMap (fun a=>[f a,g a]))[2*i]?=some (f x) ∧
      (l.flatMap (fun a=>[f a,g a]))[2*i+1]?=some (g x) := by
  induction l generalizing i with
  | nil=>simp at hit
  | cons a as ih=>
    cases i with
    | zero=>simp at hit; subst x; exact ⟨rfl,rfl⟩
    | succ i=>
      have h := ih i (by simpa using hit)
      rw [show 2*(i+1)=2*i+2 by omega,show 2*i+2+1=2*i+1+2 by omega]
      exact h

/-- The carrier choice alone determines the ordinal of the implication
clause; its two signs are fixed and its positive endpoint uses the
independent fiber certificate. -/
theorem cycle_literals (n c : Nat) (rs : List NativeSeatCoordinates.LiteralRecord)
    (cert : Certificate) (i id : Nat) (hit : cert.carrier[i]?=some id) :
    let C := cert.carrier.zipIdx.flatMap (fun (a,j)=>cycleRow n c rs cert a j)
    C[2*i]?=some (id,c+i,false) ∧
    C[2*i+1]?=some (next n (owner n rs id) (fiber rs cert.fibers (owner n rs id)) id,c+i,true) := by
  have typed : cert.carrier.zipIdx[i]?=some (id,i) := by
    simp [List.getElem?_zipIdx,hit]
  exact paired_lookup (fun a=> (a.1,c+a.2,false))
    (fun a=> (next n (owner n rs a.1) (fiber rs cert.fibers (owner n rs a.1)) a.1,c+a.2,true))
    _ i (id,i) typed

#print axioms cycle_literals

#print axioms drop_scan
#print axioms root_head
#print axioms copy_to_copy
#print axioms copy_wrap
end Paper7.DiagonalFrontend.CertifiedCycleRows
