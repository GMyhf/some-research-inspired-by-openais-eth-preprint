import Paper7.CircuitLanguagePrimeRemainder

/-! Trial every proper candidate divisor in increasing order on the
same writable counter tapes. The resulting flag equals the predicate
used in the source prime list, with one polynomial actual clock. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeTrial
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def hits (p : ℕ) : ℕ→ℕ | 0=>0 | n+1=>hits p n+(decide (p%(n+2)=0)).toNat

theorem hits_bound (p n : ℕ) : hits p n≤n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact Nat.add_le_add ih (Bool.toNat_le _)

theorem nohits (p n : ℕ) : hits p n=0 ↔ ∀j<n,p%(j+2)≠0 := by
  induction n with
  | zero=>simp [hits]
  | succ n ih=>
    rw [hits,Nat.add_eq_zero_iff,ih]
    by_cases eq:p%(n+2)=0
    · simp only [eq,decide_true,Bool.toNat_true,Nat.one_ne_zero,and_false,false_iff]
      intro h;exact h n (Nat.lt_succ_self n) eq
    · simp only [decide_eq_false eq,Bool.toNat_false,and_true]
      exact ⟨fun all_ j le=>if h:j=n then h ▸ eq else all_ j (by omega),fun all_ j lt=>all_ j (by omega)⟩

theorem source (p : ℕ) (two : 2≤p) : decide (hits p (p-2)=0)=Sparse.trial p := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,nohits,Sparse.trial_iff,Nat.prime_def_lt']
  constructor
  · intro all_
    refine ⟨two,fun j low hi divides=>?_⟩
    have no:=all_ (j-2) (by omega)
    rw [Nat.sub_add_cancel low] at no
    exact no (Nat.mod_eq_zero_of_dvd divides)
  · rintro ⟨_,h⟩ j lo zero
    exact h (j+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero zero)

def init : Stmt Z 8:=(copyAdd 5 6 4).seq ((Stmt.dec 6).seq ((Stmt.dec 6).seq ((Stmt.inc 0).seq (.inc 0))))
def finish : Stmt Z 8:=(Stmt.cond 7 (.inc 1) .skip).seq ((clear 7).seq (clear 0))
def actual : Stmt Z 8:=init.seq ((Stmt.loop 6 check).seq finish)

theorem initial (p : ℕ) (out : List Z) : Does init (clean 0 p 0 0 out) (7*p+2+4) (clean 2 p (p-2) 0 out) := by
  let s:=clean 0 p 0 0 out
  let a:=s.set 6 p
  let b:=a.set 6 (p-1)
  let c:=b.set 6 (p-2)
  let d:=c.set 0 1
  have cp := copied s (5:Fin 8) 6 4 (by decide) (by decide) (by decide) rfl
  rw [show s.reg 6+s.reg 5=p from Nat.zero_add _] at cp
  have da:Does (.dec 6) a 1 b:=Does.dec ..
  have db:Does (.dec 6) b 1 c:=by
    change Does _ _ _ (b.set 6 (p-2));rw [show p-2=p-1-1 by omega];exact Does.dec ..
  have ic:Does (.inc 0) c 1 d:=Does.inc ..
  have id_:Does (.inc 0) d 1 (d.set 0 2):=Does.inc ..
  have end_ : d.set 0 2=clean 2 p (p-2) 0 out:=by
    ext i
    · fin_cases i <;> simp [d,c,b,a,s,clean,bank,Store.set,update]
    · rfl
  rw [end_] at id_
  exact Does.seq cp (Does.seq da (Does.seq db (Does.seq ic id_)))

theorem all_divisors (p : ℕ) (out : List Z) (two : 2≤p) :
    ∃t≤(1+checking p)*(p-2)+1,Does (.loop 6 check) (clean 2 p (p-2) 0 out)
      (t:ℕ) (clean p p 0 (hits p (p-2)) out) := by
  let n:=p-2
  let path (i : ℕ):=clean (n-i+2) p i (hits p (n-i)) out
  have body (i : ℕ) (lo : i<n) : ∃c≤checking p,Does check (path (i+1)) c (path i) := by
    let j:=n-(i+1)
    have eq : n-i=j+1:=by dsimp [j];omega
    have enough : j+2≤p:=by dsimp [j,n] at *;omega
    obtain ⟨c,le,done_⟩:=checked (j+2) p i (hits p j) out (by omega) enough
    refine ⟨c,le,?_⟩
    change Does check _ _ (clean (n-i+2) p i (hits p (n-i)) out)
    rw [eq]
    exact done_
  obtain ⟨t,le,goes⟩:=bounded_countdown 6 check path n (checking p) (fun _ _=>rfl) body
  simpa only [path,Nat.sub_self,Nat.zero_add,hits,Nat.sub_zero,show n+2=p from Nat.sub_add_cancel two]
    using (show ∃u≤(1+checking p)*n+1,Does (.loop 6 check) (path n) u (path 0) from ⟨t,le,goes⟩)

theorem final_ (p bad : ℕ) (out : List Z) : Does finish (clean p p 0 bad out)
    (2+(2*bad+1+(2*p+1))) (bank 0 (decide (bad=0)).toNat 0 0 p 0 0 out) := by
  let s:=clean p p 0 bad out
  let b:=(decide (bad=0)).toNat
  let a:=bank p b 0 0 p 0 bad out
  have check_ : Does (.cond 7 (.inc 1) .skip) s 2 a := by
    by_cases h:bad=0
    · have go : Does (.inc 1) s 1 (s.set 1 1):=Does.inc ..
      have dest : s.set 1 1=a:=by
        ext i
        · fin_cases i <;>simp [s,b,a,clean,bank,Store.set,update,h]
        · rfl
      rw [dest] at go
      exact Does.yes (show s.reg 7=0 from h) go
    · have eq : a=s:=by simp [b,a,s,clean,h]
      rw [eq];exact Does.no (show s.reg 7≠0 from h) (Does.skip s)
  let c:=a.set 7 0
  have f:=cleared a (7:Fin 8)
  have g:=cleared c (0:Fin 8)
  have dest : c.set 0 0=bank 0 b 0 0 p 0 0 out:=by
    ext i
    · fin_cases i <;>simp [c,a,bank,Store.set,update]
    · rfl
  rw [dest] at g
  exact Does.seq check_ (Does.seq f g)

theorem trial (p : ℕ) (out : List Z) (two : 2≤p) :
    ∃t≤100*(p+1)^3,Does actual (clean 0 p 0 0 out) t (bank 0 (Sparse.trial p).toNat 0 0 p 0 0 out) := by
  obtain ⟨u,le,body⟩:=all_divisors p out two
  have done_:=final_ p (hits p (p-2)) out
  rw [source p two] at done_
  refine ⟨_,?_,Does.seq (initial p out) (Does.seq body done_)⟩
  have a : p-2≤p:=Nat.sub_le ..
  have b:=hits_bound p (p-2)
  have c:=Nat.mul_le_mul_left (1+checking p) a
  unfold checking at le c
  nlinarith only [le,a,b,c]
end Paper7.CircuitLanguages.Preparation.PrimeTrial
#print axioms Paper7.CircuitLanguages.Preparation.PrimeTrial.trial
