import Paper7.CircuitLanguageSparseRecord
import Paper7.CircuitLanguageCounterTransfers
import Paper7.WordMultiTapeCounterPowers
import Paper7.WordMultiTapeCounterProducts

/-! Obtain the prime quota n times two to the computed root, plus
one, on real register tapes. Its exponentially large value is
permitted only on the original-input generation side. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeStream
open Relativized Counter ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def finishQty : List (Transfer.Op 18):=[.inc 14,.inc 15,.inc 15,.clear 2,.clear 0]
def quota : Stmt Bool 18:=(copyAdd 13 0 4).seq ((Placement.rename (layout (by decide : 5≤18)) Powers.program).seq
  ((Stmt.dec 2).seq ((productAdd 12 2 14 3 4).seq (Transfer.code finishQty))))
def quotaFee (n d : ℕ) := let v:=2^d
  7*d+2+(7*d+3+((10*v+5)*d+1)+(1+(productTime n (v-1)+(3+(2*(v-1)+1+(2*d+1+1))))))

theorem quota_run (n d : ℕ) (out : Word) : ∃t≤quotaFee n d,Does quota (top (params n d 0 0 0 0) out) t
    (top (params n d (Sparse.quantity n d) 2 0 0) out) := by
  let g:=params n d 0 0 0 0
  let s:=top g out
  let v:=(2:ℕ)^d
  let f:=fun a=>host (by decide : 5≤18) g (Powers.bank d 0 a 0 out)
  have load_:=copied s (13:Fin 18) 0 4 (by decide) (by decide) (by decide) rfl
  have init : s.set 0 (s.reg 0+s.reg 13)=f 0:=by
    ext j
    · fin_cases j <;>simp +decide [s,g,f,top,params,host,layout,Powers.bank,Placement.fill,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [init] at load_
  obtain ⟨u,lu,H⟩:=Powers.raised d out
  have real:=Placement.exact H (layout (by decide : 5≤18)) s.reg
  change Does _ (f 0) u (f v) at real
  let a:=(f v).set 2 (v-1)
  have dec : Does (.dec 2) (f v) 1 a:=Does.dec ..
  have M:=multiplied a (12:Fin 18) 2 14 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  let b:=a.set 14 (n*v)
  have high : v-1+1=v:=Nat.sub_add_cancel (Nat.one_le_two_pow)
  have eq : a.reg 14+a.reg 12*(a.reg 2+1)=n*v:=by
    change 0+n*(v-1+1)=n*v;rw [Nat.zero_add,high]
  rw [eq] at M
  have ending:=Transfer.executes finishQty b (by trivial)
  have time : Transfer.cost finishQty b=3+(2*(v-1)+1+(2*d+1+1)):=by
    change 1+(1+(1+(2*(v-1)+1+(2*d+1+1))))=_;omega
  rw [time] at ending
  have dest : Transfer.output finishQty b=top (params n d (Sparse.quantity n d) 2 0 0) out:=by
    ext j
    · fin_cases j <;>simp +decide [b,a,g,f,params,top,host,layout,Powers.bank,Placement.fill,
        WordSimulation.MultiTape.Placement.Layout.prefix,Transfer.output,Transfer.Op.after,finishQty,Store.set,update,Sparse.quantity,v]
    · rfl
  rw [dest] at ending
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_right lu _) _,Does.seq load_ (Does.seq real (Does.seq dec (Does.seq M ending)))⟩
end Paper7.CircuitLanguages.Preparation.PrimeStream
#print axioms Paper7.CircuitLanguages.Preparation.PrimeStream.quota_run
