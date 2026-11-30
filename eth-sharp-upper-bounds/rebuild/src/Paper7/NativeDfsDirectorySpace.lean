import Paper7.NativeDfsDirectoryNames
import Paper7.NativeDfsDirectorySchedule

/-! Count every vertex introduced by empty and nonempty packets along
a real branch. Linear decrease of a combined edge/vertex potential
keeps every saved directory and scratch width polynomial in the root
geometry without repeated inflation. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory
open NativePhysicalSlots NativePhysicalSlots.Packing NativeGraphLabels NativeGraphTrial NativeGraphMeasure
open NativeDfsNetwork.Scan CircuitEncoding.Code

def charge (vertices edges:ℕ):ℕ:=7*vertices+24*edges
theorem inherited_bound (r:Fin V→Fin 64) (c:Fin B→Fin 64) (g:Fin 64):childV r c g≤V+B:=
  Nat.add_le_add (count (flag r g)) (count (flag c g))
theorem charge_falls (n n' e e':ℕ) (shrink:8*e'<e) (added:n'≤n+3*e):
    charge n' e'<charge n e:=by unfold charge;omega

theorem original_falls (E V B s δ j:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (d:Fin (NativePrinted.exponent (s/δ).log2 j)) (g:Fin 64) (pos:0<δ) (large:6≤(s/δ).log2)
    (live:NativePrinted.leafThreshold s (s/δ).log2<E)
    (dl:∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ) (dr:∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ):
    let r:=rowGroup x y d;let c:=colGroup x y d
    charge (childV r c g+packets (graphTag x y (NativePrinted.exponent (s/δ).log2 j))) (childE x y r c g)<charge (V+B) E:=by
  have drop:=(successor_bounds x y s δ j pos large live dl dr d g).1
  have count_:= (File.sizes E V B s δ j x y pos large live dl dr).2.1
  exact charge_falls _ _ _ _ drop (Nat.add_le_add (inherited_bound ..) count_)

theorem geometry_bound {E V B a rootN rootM:ℕ} (source:charge (V+B) E≤charge rootN rootM) (precision:a≤rootM):
    sum_ E V B a≤(charge rootN rootM+rootM+65)^2:=by
  let n:=charge rootN rootM
  have edges:E≤n:=by dsimp only [charge] at source;dsimp only [n,charge];omega
  have vertices:V+B≤n:=by dsimp only [charge] at source;dsimp only [n,charge];omega
  have p:=Nat.mul_le_mul edges (Nat.add_le_add_right vertices 2)
  change E+V+B+a+64+E*(V+B+2)≤(n+rootM+65)^2
  nlinarith

theorem ref_length (fresh:Bool) (width idx:ℕ):(reference fresh width idx).length=width+1:=by
  simp [reference,field]
theorem file_length (w:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (d:Fin a) (g:Fin 64):
    (directory w x y d g).length=(childV (rowGroup x y d) (colGroup x y d) g+packets (graphTag x y a))*(w+1):=by
  have sz {α:Type} (L:List α) (p:α→List Bool) (same:∀i,(p i).length=w+1):
      (L.flatMap p).length=L.length*(w+1):=by
    induction L with
    | nil=>simp
    | cons i L ih=>rw [List.flatMap_cons,List.length_append,ih,same,List.length_cons,Nat.succ_mul,Nat.add_comm]
  simp only [directory,oldFile,packetFile,List.length_append,
    sz (slots (inherited x y d g)) (fun i=>reference false w i.val) (fun _=>ref_length ..),
    sz (List.range _) (reference true w) (fun _=>ref_length ..),List.length_range,Nat.add_mul]
  rw [lengths x y d g]
end Paper7.NativeDfsNetwork.Directory
#print axioms Paper7.NativeDfsNetwork.Directory.original_falls
#print axioms Paper7.NativeDfsNetwork.Directory.file_length
