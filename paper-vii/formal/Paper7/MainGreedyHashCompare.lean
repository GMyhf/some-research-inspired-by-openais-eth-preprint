import Paper7.MainGreedyHashSelect
import Paper7.FinitePrecisionBitStream

/-! The comparison scans the fixed n+1 physical count bits from low to high,
retaining the decision written by the last unequal pair. Equality keeps the
first candidate in enumeration order. -/
namespace Paper7.MainGreedy

def compareBits:List Bool→List Bool→Bool→Bool×ℕ
  | a::as,b::bs,old=>
    let r:=compareBits as bs (if a=b then old else !a && b)
    (r.1,r.2+1)
  | _,_,old=>(old,0)

theorem comparison (w a b:ℕ) (old:Bool) (ha:a<2^w) (hb:b<2^w):
    let run:=compareBits (BitStream.low w a []) (BitStream.low w b []) old
    (run.1=true ↔ a<b ∨ (a=b ∧ old=true)) ∧ run.2=w:=by
  induction w generalizing a b old with
  | zero=>
    simp only [pow_zero] at ha hb
    have az:a=0:=by omega
    have bz:b=0:=by omega
    simp [az,bz,BitStream.low,compareBits]
  | succ w ih=>
    rw [pow_succ] at ha hb
    let x:=decide (a%2=1);let y:=decide (b%2=1)
    let next_:=if x=y then old else !x && y
    have result:=ih (a/2) (b/2) next_ (by omega) (by omega)
    refine ⟨result.1.trans ?_,congrArg (·+1) result.2⟩
    dsimp only [next_,x,y]
    rcases Nat.mod_two_eq_zero_or_one a with ea|ea <;>rcases Nat.mod_two_eq_zero_or_one b with eb|eb <;>
      cases old <;>simp [ea,eb] <;>omega

def bitVisit {m:ℕ} (w:ℕ) (f:Row m→ℕ) (s:Stage m) (r:Row m):Stage m:=
  let new:Record m:=(r,f r)
  let select (old:Record m):Record m:=
    if (compareBits (BitStream.low w new.2 []) (BitStream.low w old.2 []) false).1 then new else old
  ⟨some (s.best.elim new select),s.calls+1⟩

theorem bit_visit {m:ℕ} (w:ℕ) (f:Row m→ℕ) (s:Stage m) (r:Row m) (fresh:f r<2^w)
    (stored:∀a,s.best=some a→a.2<2^w):bitVisit w f s r=visit f s r:=by
  cases h:s.best with
  | none=>simp [bitVisit,visit,h]
  | some a=>
    have flag:= (comparison w (f r) a.2 false fresh (stored a h)).1
    simp only [Bool.false_eq_true,and_false,or_false] at flag
    by_cases isLess:f r<a.2
    · simp [bitVisit,visit,h,prefer,isLess,flag.mpr isLess]
    · have no:(compareBits (BitStream.low w (f r) []) (BitStream.low w a.2 []) false).1=false:=
        Bool.eq_false_iff.mpr (fun h=>isLess (flag.mp h))
      simp [bitVisit,visit,h,prefer,isLess,no]

theorem bit_fold {m:ℕ} (w:ℕ) (f:Row m→ℕ) (rs:List (Row m)) (s:Stage m)
    (bound:∀r∈rs,f r<2^w) (stored:∀a,s.best=some a→a.2<2^w):
    rs.foldl (bitVisit w f) s=rs.foldl (visit f) s:=by
  induction rs generalizing s with
  | nil=>rfl
  | cons r rs ih=>
    rw [List.foldl_cons,List.foldl_cons,bit_visit w f s r (bound _ (by simp)) stored]
    apply ih _ (fun x hx=>bound x (by simp [hx]))
    exact invariant f [r] s (fun a=>a.2<2^w) stored (fun x hx=>bound x ((List.mem_singleton.mp hx) ▸ List.mem_cons_self))

theorem bit_search {m:ℕ} (w p:ℕ) (f:Row m→ℕ) (bound:∀r∈rows m p,f r<2^w):
    stream (bitVisit w f) p [] ⟨none,0⟩=search p f:=by
  rw [scanned,stream_fold];simp only [List.reverse_nil,List.nil_append]
  exact bit_fold w f _ _ bound (by simp)

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.bit_search
