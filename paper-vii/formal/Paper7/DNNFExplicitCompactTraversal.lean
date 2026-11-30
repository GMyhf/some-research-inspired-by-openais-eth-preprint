import Paper7.DNNFExplicitPrintedEdges
import Paper7.WordMemoryPublicSortFile

/-! A finite loop over the actual modulus enumerates precisely the four
original maps in their old order. A zero test drops each self-loop.
The guarded subtraction implements reduction of a sum below twice N. -/
namespace Paper7.DNNF.Explicit.CompactFile
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

structure EdgeWriter (Z : Type) where
  put {k : ℕ}:Term k→Term k→Term k→Term k→Printer Z k
def Writes (W : EdgeWriter Z) (f : Printed.Edge→List Z):Prop:=
  ∀ {k} (x y a b:Term k) v,(W.put x y a b).text v=f ((x.eval v,y.eval v),(a.eval v,b.eval v))

def reduced (n t : Term k) (f : Term k→Printer Z k):Printer Z k:=
  ifLE n t (f (t.minus n)) (f t)
theorem reduction (n t : Term k) (f : Term k→Printer Z k) (v : Fin k→ℕ) (small:t.eval v<2*n.eval v)
    (g:ℕ→List Z) (body:∀a,(f a).text v=g (a.eval v)):
    (reduced n t f).text v=g (t.eval v%n.eval v):=by
  rw [reduced,le_test]
  by_cases h:n.eval v≤t.eval v
  · rw [if_pos h,body,Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega : t.eval v-n.eval v<n.eval v)];rfl
  · rw [if_neg h,body,Nat.mod_eq_of_lt (by omega)]

def point (W : EdgeWriter Z) (n x y : Term k):Printer Z k:=
  let one:=Term.constant 1
  let cx:=fun u=>W.put x y u y
  let cy:=fun u=>W.put x y x u
  let skip:=empty
  append (zeroTest (n.minus one) skip (reduced n (x.plus one) cx))
    (append (zeroTest (n.minus one) skip (reduced n (y.plus one) cy))
      (append (zeroTest y skip (reduced n (x.plus y) cx))
        (zeroTest x skip (reduced n (x.plus y) cy))))

theorem point_text {W : EdgeWriter Z} {f:Printed.Edge→List Z} (correct:Writes W f) (n x y:Term k)
    (v : Fin k→ℕ) (hx:x.eval v<n.eval v) (hy:y.eval v<n.eval v):
    (point W n x y).text v=(Printed.atPoint (n.eval v) (x.eval v) (y.eval v)).flatMap f:=by
  let cx:=fun (u:Term k)=>W.put x y u y
  let cy:=fun (u:Term k)=>W.put x y x u
  have rx (t : Term k) (h:t.eval v<2*n.eval v): (reduced n t cx).text v=f ((x.eval v,y.eval v),(t.eval v%n.eval v,y.eval v)):=
    reduction n t cx v h (fun j=>f ((x.eval v,y.eval v),(j,y.eval v))) (fun a=>correct x y a y v)
  have ry (t : Term k) (h:t.eval v<2*n.eval v): (reduced n t cy).text v=f ((x.eval v,y.eval v),(x.eval v,t.eval v%n.eval v)):=
    reduction n t cy v h (fun j=>f ((x.eval v,y.eval v),(x.eval v,j))) (fun a=>correct x y x a v)
  have a:=rx (x.plus (.constant 1)) (by change x.eval v+1<2*n.eval v;omega)
  have b:=ry (y.plus (.constant 1)) (by change y.eval v+1<2*n.eval v;omega)
  have c:=rx (x.plus y) (by change x.eval v+y.eval v<2*n.eval v;omega)
  have d:=ry (x.plus y) (by change x.eval v+y.eval v<2*n.eval v;omega)
  simp only [point,File.seq_text,tested,Term.minus,Term.eval,Bin.eval,empty,Printed.atPoint,List.flatMap_append]
  change (if n.eval v-1=0 then [] else (reduced n (x.plus (.constant 1)) cx).text v)++
    ((if n.eval v-1=0 then [] else (reduced n (y.plus (.constant 1)) cy).text v)++
    ((if y.eval v=0 then [] else (reduced n (x.plus y) cx).text v)++
     (if x.eval v=0 then [] else (reduced n (x.plus y) cy).text v)))=_
  rw [a,b,c,d]
  split_ifs <;>simp [Term.plus,Term.eval,Bin.eval]

def traverse (W : EdgeWriter Z) (n : Term k):Printer Z k:=
  forBound n (forBound n.up (point W n.up.up index.up index))
theorem traversed {W : EdgeWriter Z} {f:Printed.Edge→List Z} (correct:Writes W f) (n:Term k) (v:Fin k→ℕ):
    (traverse W n).text v=(Printed.entries (n.eval v)).flatMap f:=by
  rw [traverse,repeated]
  simp only [Printed.entries,List.flatMap_assoc]
  apply List.flatMap_congr;intro x hx
  rw [repeated,Term.lifted]
  apply List.flatMap_congr;intro y hy
  have smallx:=List.mem_range.mp hx;have smally:=List.mem_range.mp hy
  have nu:n.up.up.eval (extend (extend v x) y)=n.eval v:=by rw [Term.lifted,Term.lifted]
  have xi:(index.up:Term (k+2)).eval (extend (extend v x) y)=x:=by rw [Term.lifted,index_value]
  have yi:(index:Term (k+2)).eval (extend (extend v x) y)=y:=index_value ..
  rw [point_text correct _ _ _ _ (by simpa only [nu,xi] using smallx) (by simpa only [nu,yi] using smally),nu,xi,yi]

end Paper7.DNNF.Explicit.CompactFile
#print axioms Paper7.DNNF.Explicit.CompactFile.traversed
