import Paper7.AlgebraPermissionCoordinateAccumulate

/-! A sequential sum of addressed triple products. Operands stay in the
immutable input prefix. The running partial sum resides at the exact
position printed for the next row block. -/
namespace Paper7.PermissionCoordinateSweep
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionCoordinateAccumulate
variable {I:Type}
abbrev Three (A:Type):=A×A×A
def spot (w d i:ℕ):=d+3*stride w*i
def block (w:ℕ) (addr:I→Three ℕ) (d:ℕ) (i:I):=step w (addr i).1 (addr i).2.1 (addr i).2.2 d
def sweep (w:ℕ) (addr:I→Three ℕ):ℕ→List I→List Row
  | _,[]=>[]
  | d,i::is=>block w addr d i++sweep w addr (destination w d) is

theorem chain (w d i j:ℕ):spot w (spot w d i) j=spot w d (i+j):=by unfold spot;ring
theorem next (w d:ℕ):destination w d=spot w d 1:=by simp [destination,upper,spot]

theorem join (w:ℕ) (addr:I→Three ℕ) (a b:List I) (d:ℕ):
    sweep w addr d (a++b)=sweep w addr d a++sweep w addr (spot w d a.length) b:=by
  induction a generalizing d with
  | nil=>simp [sweep,spot]
  | cons i a ih=>
    simp only [List.cons_append,sweep,ih,List.length_cons,List.append_assoc]
    rw [next,chain,add_comm 1 a.length]

def term {w:ℕ} (values:I→Three (Word w)) (i:I):=(values i).1*(values i).2.1*(values i).2.2

def ready {w:ℕ} (m:ℤ→Bool) (bank:ℕ) (addr:I→Three ℕ) (values:I→Three (Word w)) (i:I):Prop:=
  (addr i).1+w≤bank ∧ (addr i).2.1+w≤bank ∧ (addr i).2.2+w≤bank ∧
  view m (addr i).1 w=encode w (values i).1 ∧ view m (addr i).2.1 w=encode w (values i).2.1 ∧
  view m (addr i).2.2 w=encode w (values i).2.2

theorem execute (w bank:ℕ) (addr:I→Three ℕ) (values:I→Three (Word w)) (l:List I)
    (d:ℕ) (m:ℤ→Bool) (s:Word w) (bank_ok:bank≤d) (input:∀i∈l,ready m bank addr values i) (current:view m d w=encode w s):
    let final_:=rows 0 m (sweep w addr d l)
    (∀j:ℕ,j<bank → final_ j=m j) ∧
    view final_ (spot w d l.length) w=encode w (s+(l.map (term values)).sum):=by
  induction l generalizing d m s with
  | nil=>simp [sweep,rows,spot,current]
  | cons i l ih=>
    have h:=input i List.mem_cons_self
    let a:=addr i
    let z:=values i
    let after:=rows 0 m (block w addr d i)
    let d':=destination w d
    have cut:d≤upper d w 1:=by unfold upper;omega
    have more:d≤d':=by unfold d' destination upper;omega
    have one:=effect w a.1 a.2.1 a.2.2 d m (h.1.trans bank_ok) (h.2.1.trans bank_ok) (h.2.2.1.trans bank_ok)
    have old:∀j:ℕ,j<bank → after j=m j:=fun j hj=>one.1 j (hj.trans_le (bank_ok.trans cut))
    have calculated:view after d' w=encode w (s+term values i):=one.2 z.1 z.2.1 z.2.2 s h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 current
    have tail:∀j∈l,ready after bank addr values j:=by
      intro j hj;obtain ⟨a,b,c,ax,by_,cz⟩:=input j (List.mem_cons_of_mem _ hj)
      exact ⟨a,b,c,(below_view m after bank _ w old a).trans ax,(below_view m after bank _ w old b).trans by_,
        (below_view m after bank _ w old c).trans cz⟩
    obtain ⟨kept,val⟩:=ih d' after (s+term values i) (bank_ok.trans more) tail calculated
    dsimp only;simp only [sweep,rows_append]
    refine ⟨fun j hj=>(kept j hj).trans (old j hj),?_⟩
    have atEnd:spot w d' l.length=spot w d (i::l).length:=by
      unfold d';rw [next,chain,List.length_cons];congr 1;omega
    rw [atEnd] at val;simpa only [List.map_cons,List.sum_cons,add_assoc] using val

#print axioms join
#print axioms execute
end Paper7.PermissionCoordinateSweep
