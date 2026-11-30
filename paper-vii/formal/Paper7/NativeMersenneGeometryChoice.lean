import Paper7.NativeMersenneAggregationRun
import Paper7.NativeMersenneCompleteBudget

/-! The public packet dimension and number of full packets determine
the selected row and packet counts on the balanced family. Three
bounded equality scans compute them without numerical advice. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def select (N:Term k) (x y:Term (k+1)) (body:Family (k+1)):Family k:=.each N (.branch x y body .empty)

theorem single_flat {A:Type*} (f:ℕ→List A) (x:ℕ) (ys:List ℕ) (nd:ys.Nodup):
    ys.flatMap (fun j=>if j=x then f j else [])=if x∈ys then f x else []:=by
  induction ys with
  | nil=>simp
  | cons i ys ih=>
    obtain ⟨new_,tail_⟩:=List.nodup_cons.mp nd
    by_cases same:i=x
    · subst i;simp [ih tail_,new_]
    · simp [ih tail_,same,Ne.symm same]

theorem select_rows (N:Term k) (x y:Term (k+1)) (F:Family (k+1)) (v:Fin k→ℕ) (u:ℕ) (bound:u<N.eval v)
    (unique:∀j,x.eval (extend v j)=y.eval (extend v j) ↔ j=u):
    (select N x y F).rows v=F.rows (extend v u):=by
  simp only [select,Family.rows,unique]
  exact (single_flat (fun j=>F.rows (extend v j)) u _ List.nodup_range).trans (if_pos (List.mem_range.mpr bound))

def inc (t:Term k):Term k:=t.plus (.constant 1)
def mult (c:ℕ) (t:Term k):Term k:=(Term.constant c).times t

def packets (w ell n H B rows:Term k):Family k:=
  select (inc B) (mult 64 (last k)) (mult 63 B.up)
    (code w.up ell.up n.up (twice H.up) rows.up H.up (last k))
def chosenRows (w ell n H B S:Term k):Family k:=
  select (inc H) ((mult 64 S.up).times (inc (last k))) (twice H.up)
    (packets w.up ell.up n.up H.up B.up (last k))
def discover (w ell n a H B:Term k):Family k:=
  select (inc a) (mult 2 ((last k).times (last k))) a.up
    (chosenRows w.up ell.up n.up H.up B.up (last k))

theorem discovered (w ell n a H B:Term l) (v:Fin l→ℕ) (s:ℕ)
    (av:a.eval v=Scale.a s) (hv:H.eval v=Scale.side s/2) (bv:B.eval v=Scale.allPackets s):
    let F:=discover w ell n a H B
    let e1:=extend v (Scale.sq s);let e2:=extend e1 (Scale.k s);let e3:=extend e2 (Scale.chosen s)
    F.rows v=(code w.up.up.up ell.up.up.up n.up.up.up (twice H.up.up.up) (last (l+1)).up H.up.up.up (last (l+2))).rows e3:=by
  let h:=Scale.side s/2
  have ps:0<Scale.sq s:=Nat.two_pow_pos _
  have side:Scale.side s=64*Scale.sq s*(Scale.k s+1):=(Scale.scaled s).2.2.1
  have even:2*h=Scale.side s:=by
    have half:Scale.side s=2*(32*Scale.sq s*(Scale.k s+1)):=by rw [side];ring
    unfold h;rw [half,Nat.mul_div_cancel_left _ (by decide:0<2)]
  have h_:=Scale.side_room s
  have bs:Scale.allPackets s=64*Scale.blocks s:=by
    have eq_:Scale.allPackets s*Scale.side s=(64*Scale.blocks s)*Scale.side s:=(Scale.counts s).2.trans (Scale.balanced_size s).2
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) eq_
  have rr:Scale.sq s≤Scale.a s:=by change Scale.sq s≤2*(Scale.sq s)^2;nlinarith
  dsimp only;rw [discover,select_rows (u:=Scale.sq s)]
  · rw [chosenRows,select_rows (u:=Scale.k s)]
    · rw [packets,select_rows (u:=Scale.chosen s)]
      · simp only [inc,Term.plus,Term.eval,Bin.eval,Term.lifted,bv,bs,Scale.chosen];omega
      · intro j;simp only [mult,Term.times_value,Term.lifted,last_value,Term.eval,bv,bs,Scale.chosen];omega
    · simp only [inc,Term.plus,Term.eval,Bin.eval,Term.lifted,hv]
      change Scale.k s<2^(Scale.a s)/2+1;omega
    · intro j;simp only [mult,twice,inc,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,last_value,hv]
      change 64*Scale.sq s*(j+1)=2*h ↔ j=Scale.k s
      rw [even,side, Nat.mul_right_inj (by omega:64*Scale.sq s≠0)];omega
  · change Scale.sq s<a.eval v+1;omega
  · intro j;simp only [mult,last_value,Term.times_value,Term.eval,Term.lifted,av]
    change 2*(j*j)=2*(Scale.sq s)^2 ↔ j=Scale.sq s
    constructor
    · intro equal;have sq_:j^2=(Scale.sq s)^2:=by nlinarith only [equal]
      exact Nat.pow_left_injective (by decide:(2:ℕ)≠0) sq_
    · intro equal;rw [equal,pow_two]

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.discovered
