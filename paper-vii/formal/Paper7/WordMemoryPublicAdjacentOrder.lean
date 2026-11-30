import Paper7.WordMemoryPublicAdjacentCore
import Paper7.WordMemoryPublicProcessorValues

/-! The original accepting adjacent-check block consists of the local
row gates, one base truth gate and one suffix conjunction for every row.
This identity retains the exact original gate ordering. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
open GateClauses Bitonic Arithmetic

def previous (f : ℕ → α) (j : ℕ):Option α:=if j=0 then none else some (f (j-1))
def localAux (f : ℕ → Row I b B t) (v : I → Bool) (j : ℕ):=
  values (one (f j) (previous f j)) v

theorem accepted_range (f : ℕ → Row I b B t) (v : I → Bool) (a n : ℕ)
    (yes:(checks (previous f a) ((List.range' a n).map f)).run v ()=true):
    values (checks (previous f a) ((List.range' a n).map f)) v=
      (List.range' a n).flatMap (localAux f v)++List.replicate (n+1) true:=by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>
    have prev:previous f (a+1)=some (f a):=by simp [previous]
    have shape:checks (previous f a) ((List.range' a (n+1)).map f)=Block.combine (· && ·)
        (one (f a) (previous f a)) (checks (some (f a)) ((List.range' (a+1) n).map f)):=rfl
    rw [shape,Block.run_combine,Bool.and_eq_true_iff] at yes
    rw [shape]
    change (values (one _ _) v++values (checks (some (f a)) _) v)++
      [(one (f a) (previous f a)).run v () && (checks (some (f a)) ((List.range' (a+1) n).map f)).run v ()]=_
    rw [yes.1,yes.2,←prev,ih (a+1) (prev ▸ yes.2)]
    change (_ ++ (_ ++ List.replicate (n+1) true))++[true]=(_++_)++List.replicate (n+1+1) true
    simp only [List.append_assoc,List.replicate_succ' (n:=n+1)];rfl

def wordPins (b B t k j : ℕ):PackedLog.Row (Port k (PackedLog.width b B t)) b B t:=
  fun i=>(⟨j%slots k,Nat.mod_lt _ (slots_pos k)⟩,i)
theorem all_pins (b B t k : ℕ):
    pins b B t k=(List.range (slots k)).map (wordPins b B t k):=by
  apply List.ext_getElem
  · simp [pins]
  · intro i hi hj
    have h:i<slots k:=by simpa using hj
    simp only [pins,List.getElem_map,List.getElem_finRange,List.getElem_range]
    funext j;change ((⟨i,h⟩:Fin (slots k)),j)=((⟨i%slots k,Nat.mod_lt _ (slots_pos k)⟩:Fin (slots k)),j)
    congr 1;apply Fin.ext;exact (Nat.mod_eq_of_lt h).symm

theorem original_suffix (b B t k : ℕ) (x : ℕ → Code b B t)
    (yes:(checks none (pins b B t k)).run (stimulus k (PackedLog.width b B t) x) ()=true):
    values (checks none (pins b B t k)) (stimulus k (PackedLog.width b B t) x)=
      (List.range (slots k)).flatMap (localAux (wordPins b B t k) (stimulus k (PackedLog.width b B t) x))++
        List.replicate (slots k+1) true:=by
  rw [all_pins,List.range_eq_range'] at yes ⊢
  exact accepted_range _ _ 0 (slots k) yes

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent.original_suffix
