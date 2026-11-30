import Paper7.AlgebraPermissionRightPortNumber
import Paper7.PermissionBareFieldChoice

/-! One bounded public arithmetic program for every dense whole-packet
wire. Quotients and remainders are physical bounded integer searches. -/
namespace Paper7.PermissionRightNumberField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter PermissionBarePhysicalField
open PermissionRightPortNumber PermissionRightPageNumber
abbrev F (n:ℕ):=PermissionBarePhysicalField.Field n
def val (n:ℕ):F k:=input (.constant n)
theorem literal (n:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ):Exact (val n) v m c n:=entered _ _ _ _
def swap_ (u v:F k):F k:=(u.sub (u.rem (val 64))).add (v.rem (val 64))
theorem swapped {u v:F k} (a:Exact u env m c x) (b:Exact v env m c y):Exact (swap_ u v) env m c (low x y):=
  (a.minus (a.mod (literal 64 ..) (by decide))).plus (b.mod (literal 64 ..) (by decide))
def flip (A C p:F k):F k:=
  let u:=(p.quot C).quot A;let v:=(p.quot C).rem A
  ((((swap_ u v).mul A).add (swap_ v u)).mul C).add (p.rem C)
theorem turned {A C p:F k} (a:Exact A env m c A₀) (b:Exact C env m c C₀) (q:Exact p env m c j)
    (aa:0<A₀) (bb:0<C₀):Exact (flip A C p) env m c (flip_ A₀ C₀ j):=by
  let u:=(q.div b bb).div a aa;let v:=(q.div b bb).mod a aa
  exact ((((swapped u v).times a).plus (swapped v u)).times b).plus (q.mod b bb)

def regular (A C W p:F k):F k:=
  let page:=p.quot W;let x:=p.rem W;let b:=x.rem (val 2)
  ((((val 1).sub b).mul page).add (b.mul (flip A C page))).mul W |>.add x

theorem free_ {L:ℕ} {A C W p:F k} (a:Exact A env m c A₀) (b:Exact C env m c C₀) (w:Exact W env m c L) (j:Exact p env m c r)
    (Apos:0<A₀) (Cpos:0<C₀) (Wpos:0<L):
    Exact (regular A C W p) env m c ((if r%L%2=1 then flip_ A₀ C₀ (r/L) else r/L)*L+r%L):=by
  have page:=j.div w Wpos;have x:=j.mod w Wpos;have bit:=x.mod (literal 2 ..) (by decide)
  have h:=((((literal 1 ..).minus bit).times page).plus (bit.times (turned a b page Apos Cpos))).times w |>.plus x
  by_cases on:r%L%2=1
  · simpa only [on,if_true,Nat.sub_self,zero_mul,one_mul,zero_add] using h
  · have off:r%L%2=0:=by omega
    simpa only [off,if_neg (by decide:¬(0:ℕ)=1),Nat.sub_zero,zero_mul,one_mul,add_zero] using h

def program (h A C W r:Term k):F k:=
  let two:=(Term.constant 2).times h;let four:=(Term.constant 4).times h
  let x:=input r;let w:=input W;let d:=w.sub (val 2);let rest:=x.sub (input four)
  choose r two (x.mul w)
    (choose r four (((x.sub (input two)).mul w).add (w.sub (val 1)))
    (choose r (two.times W) (((rest.quot d).mul w).add ((val 1).add (rest.rem d)))
      (regular (input A) (input C) w x)))

theorem computed (h A C W r:Term k) (env:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ)
    (ap:0<A.eval env) (cp:0<C.eval env) (wp:2<W.eval env):
    Exact (program h A C W r) env m c (serial (h.eval env) (A.eval env) (C.eval env) (W.eval env) (r.eval env)):=by
  let T:=(Term.constant 2).times h;let F:=(Term.constant 4).times h
  let H:=h.eval env;let X:=r.eval env;let L:=W.eval env
  have two:T.eval env=2*H:=Term.times_value ..;have four:F.eval env=4*H:=Term.times_value ..
  have both:(T.times W).eval env=2*H*L:=by rw [Term.times_value,two]
  have x:=entered r env m c;have w:=entered W env m c
  have d:=w.minus (literal 2 env m c)
  have t:=entered T env m c;have f:=entered F env m c;rw [two] at t;rw [four] at f
  dsimp only [program,serial]
  split
  · rename_i yes;exact choose_left _ _ _ _ _ _ _ _ (two ▸ yes) (x.times w)
  · rename_i no;apply choose_right _ _ _ _ _ _ _ _ (two ▸ Nat.le_of_not_gt no)
    split
    · rename_i yes;exact choose_left _ _ _ _ _ _ _ _ (four ▸ yes) (((x.minus t).times w).plus (w.minus (literal 1 ..)))
    · rename_i no';apply choose_right _ _ _ _ _ _ _ _ (four ▸ Nat.le_of_not_gt no')
      split
      · rename_i yes;have cut:=x.minus f
        exact choose_left _ _ _ _ _ _ _ _ (both ▸ yes) (((cut.div d (by omega)).times w).plus ((literal 1 ..).plus (cut.mod d (by omega))))
      · rename_i no_;exact choose_right _ _ _ _ _ _ _ _ (both ▸ Nat.le_of_not_gt no_) (free_ (entered A env m c) (entered C env m c) w x ap cp (by omega))

#print axioms computed
end Paper7.PermissionRightNumberField
