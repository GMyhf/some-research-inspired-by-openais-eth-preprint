import Paper7.DNNFExplicitPinnedBinary
import Paper7.DNNFExplicitPrintedEdges

/-! Public nested coordinates and the four fixed transition labels act
on a row emitter which also retains its original file-size parameters. -/
namespace Paper7.DNNF.Explicit.PinnedFile
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

def ReadPlan.bits (a:ReadPlan k) (v:Fin k→ℕ) (m:ℤ→Bool):=(a.keys v).map (fun j:ℕ=>m j)
theorem cell_bit (a:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):(ReadPlan.cell a).bits v m=[m (a.eval v)]:=rfl
theorem append_bits (a b:ReadPlan k) (v:Fin k→ℕ) (m:ℤ→Bool):
    (a.append_ b).bits v m=a.bits v m++b.bits v m:=List.map_append
theorem each_bits (n:Term k) (a:ReadPlan (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool):
    (ReadPlan.each_ n a).bits v m=(List.range (n.eval v)).flatMap (fun i=>a.bits (extend v i) m):=
  List.map_flatMap ..
theorem at_le (a b:Term k) (p q:ReadPlan k) (v:Fin k→ℕ) (m:ℤ→Bool):
    (ReadPlan.atLE a b p q).bits v m=if a.eval v≤b.eval v then p.bits v m else q.bits v m:=by
  by_cases h:a.eval v≤b.eval v <;>simp [ReadPlan.bits,ReadPlan.atLE,h]
def modular (n u:Term k) (p:Term k→ReadPlan k):ReadPlan k:=
  .atLE n u (p (u.minus n)) (p u)
theorem modular_bits (n u:Term k) (p:Term k→ReadPlan k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (cap:u.eval v<2*n.eval v) (f:ℕ→List Bool)
    (inside:∀a:Term k,a.eval v<n.eval v→(p a).bits v m=f (a.eval v)):
    (modular n u p).bits v m=f (u.eval v%n.eval v):=by
  rw [modular,at_le]
  by_cases gt:n.eval v≤u.eval v
  · have small:(u.minus n).eval v<n.eval v:=by change u.eval v-n.eval v<n.eval v;omega
    rw [if_pos gt,inside _ small,Nat.mod_eq_sub_mod gt,Nat.mod_eq_of_lt (show u.eval v-n.eval v<n.eval v from small)];rfl
  · rw [if_neg gt,inside _ (by omega),Nat.mod_eq_of_lt (by omega)]

def onlyPositive (t:Term k) (body:ReadPlan k):ReadPlan k:=.atLE t (.constant 0) .none_ body
theorem positive_bits (t:Term k) (p:ReadPlan k) (v:Fin k→ℕ) (m:ℤ→Bool):
    (onlyPositive t p).bits v m=if t.eval v=0 then [] else p.bits v m:=by
  rw [onlyPositive,at_le];change (if t.eval v≤0 then [] else _) = _;simp

def visits (n x y:Term k) (w:Term k→Term k→Term k→Term k→ReadPlan k):ReadPlan k:=
  let one:=Term.constant 1
  let cx:=fun u=>w x y u y
  let cy:=fun u=>w x y x u
  .append_ (onlyPositive (n.minus one) (modular n (x.plus one) cx))
    (.append_ (onlyPositive (n.minus one) (modular n (y.plus one) cy))
      (.append_ (onlyPositive y (modular n (x.plus y) cx))
        (onlyPositive x (modular n (x.plus y) cy))))

theorem visit_bits (n x y:Term k) (w:Term k→Term k→Term k→Term k→ReadPlan k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (hx:x.eval v<n.eval v) (hy:y.eval v<n.eval v) (f:Printed.Edge→List Bool)
    (valid:∀a b c d:Term k,a.eval v<n.eval v→b.eval v<n.eval v→c.eval v<n.eval v→d.eval v<n.eval v→
      (w a b c d).bits v m=f ((a.eval v,b.eval v),(c.eval v,d.eval v))):
    (visits n x y w).bits v m=(Printed.atPoint (n.eval v) (x.eval v) (y.eval v)).flatMap f:=by
  let cx:=fun u:Term k=>w x y u y
  let cy:=fun u:Term k=>w x y x u
  have rx (t:Term k) (h:t.eval v<2*n.eval v):
      (modular n t cx).bits v m=f ((x.eval v,y.eval v),(t.eval v%n.eval v,y.eval v)):=
    modular_bits n t cx v m h (fun i=>f ((x.eval v,y.eval v),(i,y.eval v))) (fun a ha=>valid x y a y hx hy ha hy)
  have ry (t:Term k) (h:t.eval v<2*n.eval v):
      (modular n t cy).bits v m=f ((x.eval v,y.eval v),(x.eval v,t.eval v%n.eval v)):=
    modular_bits n t cy v m h (fun i=>f ((x.eval v,y.eval v),(x.eval v,i))) (fun a ha=>valid x y x a hx hy hx ha)
  have a:=rx (x.plus (.constant 1)) (by change x.eval v+1<2*n.eval v;omega)
  have b:=ry (y.plus (.constant 1)) (by change y.eval v+1<2*n.eval v;omega)
  have c:=rx (x.plus y) (by change x.eval v+y.eval v<2*n.eval v;omega)
  have d:=ry (x.plus y) (by change x.eval v+y.eval v<2*n.eval v;omega)
  simp only [visits,append_bits,positive_bits,Term.minus,Term.eval,Bin.eval,Printed.atPoint,List.flatMap_append]
  change (if n.eval v-1=0 then [] else (modular n (x.plus (.constant 1)) cx).bits v m)++
    ((if n.eval v-1=0 then [] else (modular n (y.plus (.constant 1)) cy).bits v m)++
    ((if y.eval v=0 then [] else (modular n (x.plus y) cx).bits v m)++
     (if x.eval v=0 then [] else (modular n (x.plus y) cy).bits v m)))=_
  rw [a,b,c,d]
  split_ifs <;>simp [Term.plus,Term.eval,Bin.eval]

def grid (n:Term k) (p:ReadPlan (k+2)):ReadPlan k:=.each_ n (.each_ n.up p)
theorem grid_bits (n:Term k) (p:ReadPlan (k+2)) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ→List Bool)
    (body:∀x<n.eval v,∀y<n.eval v,p.bits (extend (extend v x) y) m=f x y):
    (grid n p).bits v m=(List.range (n.eval v)).flatMap (fun x=>(List.range (n.eval v)).flatMap (f x)):=by
  rw [grid,each_bits];apply List.flatMap_congr;intro x hx
  rw [each_bits,Term.lifted];apply List.flatMap_congr;intro y hy
  exact body x (List.mem_range.mp hx) y (List.mem_range.mp hy)

end Paper7.DNNF.Explicit.PinnedFile
#print axioms Paper7.DNNF.Explicit.PinnedFile.visit_bits
