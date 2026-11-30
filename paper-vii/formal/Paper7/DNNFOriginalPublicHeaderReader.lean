import Paper7.DNNFOriginalPublicRawFamily

/-! The bare binary header controls a real counter program. Three
unary terminators choose the declared dimensions. The following total
and cutoff each have a+1 bits; one further bit is the pruning choice.
Only the subsequent payload reaches the original tree/CNF parser. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Call
open SourceTape SourceTape.BagSource

def regs (x y z a v r : ℕ):Fin 7→ℕ:=![x,y,z,a,v,r,0]
def st (x y z a v r : ℕ) (s : Store Z k):=pack (regs x y z a v r) s
def left (c : Stmt Z 7):Stmt Z (7+k+1):=Stmt.Placement.rename (parentBank 7 k) c
def right (c : Stmt Z k):Stmt Z (7+k+1):=Stmt.Placement.rename (localBank 7 k) c

def fillCount : Stmt Z 7:=.seq (.inc 2) (.seq (copyAdd 3 5 6) (.seq (copyAdd 3 5 6) (advance 5 3)))
def scan (f : Raw.Input→Stmt Z k) (b : Bool):Stmt Z (7+k+1):=
  .cond (parent k (0:Fin 7)) (if b then .seq (left (.inc 3)) (right (f .digit)) else left (.inc 0))
    (.cond (parent k (1:Fin 7)) (if b then left (.inc 4) else left (.inc 1))
      (.cond (parent k (2:Fin 7)) (if b then right (f .slot) else left fillCount)
        (.cond (parent k (5:Fin 7)) (right (f (.bit b))) (left (.dec 5)))))

theorem mask0 (x y z a v r n : ℕ):update (regs x y z a v r) 0 n=regs n y z a v r:=by funext i;fin_cases i <;> rfl
theorem mask1 (x y z a v r n : ℕ):update (regs x y z a v r) 1 n=regs x n z a v r:=by funext i;fin_cases i <;> rfl
theorem mask2 (x y z a v r n : ℕ):update (regs x y z a v r) 2 n=regs x y n a v r:=by funext i;fin_cases i <;> rfl
theorem mask3 (x y z a v r n : ℕ):update (regs x y z a v r) 3 n=regs x y z n v r:=by funext i;fin_cases i <;> rfl
theorem mask4 (x y z a v r n : ℕ):update (regs x y z a v r) 4 n=regs x y z a n r:=by funext i;fin_cases i <;> rfl
theorem mask5 (x y z a v r n : ℕ):update (regs x y z a v r) 5 n=regs x y z a v n:=by funext i;fin_cases i <;> rfl

theorem changeReg {u v:Fin 7→ℕ} (s : Store Z k) (r : Fin 7) (set_:update u r (u r+1)=v):
    Does (left (.inc r)) (pack u s) 1 (pack v s):=by
  have h:=Does.inc (⟨u,s.out⟩:Store Z 7) r
  change Does _ _ 1 (⟨update u r (u r+1),s.out⟩:Store Z 7) at h
  rw [set_] at h
  exact preserve_child s.reg h

theorem ref (s : Store Z k) (u : Fin 7→ℕ) (j : Fin 7):(pack u s).reg (parent k j)=u j:=at_parent ..

theorem original_a (f : Raw.Input→Stmt Z k) (a : ℕ) (run_:Does (f .digit) s h t):
    Does (scan f true) (st 0 0 0 a 0 0 s) (1+(1+h)) (st 0 0 0 (a+1) 0 0 t):=by
  apply Does.yes (ref ..)
  exact Does.seq (changeReg s 3 (mask3 ..)) (local_run _ run_)
theorem end_a (f : Raw.Input→Stmt Z k) (a : ℕ) (s : Store Z k):
    Does (scan f false) (st 0 0 0 a 0 0 s) 2 (st 1 0 0 a 0 0 s):=Does.yes (ref ..) (changeReg s 0 (mask0 ..))
theorem visible (f : Raw.Input→Stmt Z k) (a v : ℕ) (s : Store Z k):
    Does (scan f true) (st 1 0 0 a v 0 s) (1+(1+1)) (st 1 0 0 a (v+1) 0 s):=by
  apply Does.no (by rw [st,ref];exact Nat.one_ne_zero)
  exact Does.yes (ref ..) (changeReg s 4 (mask4 ..))
theorem end_visible (f : Raw.Input→Stmt Z k) (a v : ℕ) (s : Store Z k):
    Does (scan f false) (st 1 0 0 a v 0 s) (1+(1+1)) (st 1 1 0 a v 0 s):=by
  apply Does.no (by rw [st,ref];exact Nat.one_ne_zero)
  exact Does.yes (ref ..) (changeReg s 1 (mask1 ..))
theorem original_w (f : Raw.Input→Stmt Z k) (a v : ℕ) (run_:Does (f .slot) s h t):
    Does (scan f true) (st 1 1 0 a v 0 s) (1+(1+(1+h))) (st 1 1 0 a v 0 t):=by
  apply Does.no (by rw [st,ref];exact Nat.one_ne_zero)
  apply Does.no (by rw [st,ref];exact Nat.one_ne_zero)
  exact Does.yes (ref ..) (local_run _ run_)

theorem count_load (a v : ℕ) (os : List Z):
    Does fillCount (⟨regs 1 1 0 a v 0,os⟩:Store Z 7) (1+((7*a+2)+((7*a+2)+(3+1)))) ⟨regs 1 1 1 a v (2*a+3),os⟩:=by
  let S (z r : ℕ):Store Z 7:=⟨regs 1 1 z a v r,os⟩
  have h:Does (.inc 2) (S 0 0) 1 (S 1 0):=by
    have h:=Does.inc (S 0 0) 2
    change Does _ _ 1 (⟨update (regs 1 1 0 a v 0) 2 1,os⟩:Store Z 7) at h
    rw [mask2] at h;exact h
  have copied_ (r : ℕ):Does (copyAdd 3 5 6) (S 1 r) (7*a+2) (S 1 (r+a)):=by
    have h:=copied (S 1 r) 3 5 6 (by decide) (by decide) (by decide) rfl
    change Does _ _ _ (⟨update (regs 1 1 1 a v r) 5 (r+a),os⟩:Store Z 7) at h
    rw [mask5] at h;exact h
  have adv:=Stmt.advanced (S 1 (a+a)) 5 3
  change Does _ _ 4 (⟨update (regs 1 1 1 a v (a+a)) 5 (a+a+3),os⟩:Store Z 7) at adv
  rw [mask5,show a+a+3=2*a+3 by omega] at adv
  have first_:=copied_ 0;rw [Nat.zero_add] at first_
  exact Does.seq h (Does.seq first_ (Does.seq (copied_ a) adv))

theorem end_w (f : Raw.Input→Stmt Z k) (a v : ℕ) (s : Store Z k):
    Does (scan f false) (st 1 1 0 a v 0 s) (14*a+12) (st 1 1 1 a v (2*a+3) s):=by
  rw [show 14*a+12=1+(1+(1+(1+((7*a+2)+((7*a+2)+(3+1)))))) by omega]
  apply Does.no (by rw [st,ref];exact Nat.one_ne_zero)
  apply Does.no (by rw [st,ref];exact Nat.one_ne_zero)
  exact Does.yes (ref ..) (preserve_child s.reg (count_load a v s.out))

theorem ignored (f : Raw.Input→Stmt Z k) (a v r : ℕ) (b : Bool) (s : Store Z k):
    Does (scan f b) (st 1 1 1 a v (r+1) s) (1+(1+(1+(1+1)))) (st 1 1 1 a v r s):=by
  iterate 3 apply Does.no (by rw [st,ref];exact Nat.one_ne_zero)
  apply Does.no (by rw [st,ref];exact Nat.succ_ne_zero r)
  have h:=Does.dec (⟨regs 1 1 1 a v (r+1),s.out⟩:Store Z 7) 5
  change Does _ _ 1 (⟨update (regs 1 1 1 a v (r+1)) 5 r,s.out⟩:Store Z 7) at h
  rw [mask5] at h;exact preserve_child s.reg h

theorem original_bit (f : Raw.Input→Stmt Z k) (a v : ℕ) (b : Bool) (run_:Does (f (.bit b)) s h t):
    Does (scan f b) (st 1 1 1 a v 0 s) (1+(1+(1+(1+h)))) (st 1 1 1 a v 0 t):=by
  iterate 3 apply Does.no (by rw [st,ref];exact Nat.one_ne_zero)
  exact Does.yes (ref ..) (local_run _ run_)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader.end_w
