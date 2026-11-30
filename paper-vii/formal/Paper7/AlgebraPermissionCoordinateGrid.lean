import Paper7.AlgebraPermissionCoordinateBlocks

/-! Three nested actual loops for a selected coefficient of a jet
product over a finite free order. The input consists of both full
coordinate arrays followed by all entries of the multiplication table. -/
namespace Paper7.PermissionCoordinateGrid
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionCoordinateAccumulate
  PermissionCoordinateSweep PermissionCoordinateBlocks
open scoped BigOperators
abbrev Key:=ℕ×ℕ×ℕ
def row (e r i:ℕ):List Key:=(List.range e).map (fun j=>(r,i,j))
def slice (e r:ℕ):List Key:=(List.range e).flatMap (row e r)
def grid (e q:ℕ):List Key:=(List.range (q+1)).flatMap (slice e)
theorem row_len (e r i:ℕ):(row e r i).length=e:=by simp [row]
theorem slice_len (e r:ℕ):(slice e r).length=e*e:=blocks_length _ e e (row_len e r)
theorem grid_len (e q:ℕ):(grid e q).length=(q+1)*(e*e):=blocks_length _ _ _ (slice_len e)

def keyIndex (e:ℕ) (u:Key):=(u.1*e+u.2.1)*e+u.2.2
def xAddr (w e r i:ℕ):=w*(r*e+i)
def yAddr (w ell e r j:ℕ):=w*(ell*e+r*e+j)
def tAddr (w ell e i j k:ℕ):=w*(2*(ell*e)+(i*e+j)*e+k)
def bank (w ell e:ℕ):=w*(2*(ell*e)+e*e*e)
def addr (w ell e q k:ℕ) (u:Key):Three ℕ:=
  (xAddr w e u.1 u.2.1,yAddr w ell e (q-u.1) u.2.2,tAddr w ell e u.2.1 u.2.2 k)
def code_ (w ell e q k:ℕ):List Row:=program w (bank w ell e) (addr w ell e q k) (grid e q)

theorem schedule (w ell e q k:ℕ):code_ w ell e q k=
    zeroRows w (bank w ell e)++(List.range (q+1)).flatMap (fun r=>(List.range e).flatMap (fun i=>
      (List.range e).flatMap (fun j=>block w (addr w ell e q k)
        (spot w (bank w ell e) (keyIndex e (r,i,j))) (r,i,j)))):=by
  unfold code_ program grid
  rw [blocks _ _ _ _ _ (e*e) (slice_len e)]
  congr 1;apply congrArg (fun f=>(List.range (q+1)).flatMap f);funext r
  unfold slice;rw [blocks _ _ _ _ _ e (row_len e r)]
  apply congrArg (fun f=>(List.range e).flatMap f);funext i
  unfold row;rw [repeated]
  apply congrArg (fun f=>(List.range e).flatMap f);funext j
  rw [chain,chain];unfold keyIndex
  congr 2;ring

theorem bounds {e q:ℕ} {u:Key} (hu:u∈grid e q):u.1≤q ∧ u.2.1<e ∧ u.2.2<e:=by
  obtain ⟨r,hr,hm⟩:=List.mem_flatMap.mp hu
  obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp hm
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hm
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hr),List.mem_range.mp hi,List.mem_range.mp hj⟩

theorem address_lt (i j m n:ℕ) (hi:i<m) (hj:j<n):i*n+j<m*n:=by
  calc i*n+j < i*n+n := Nat.add_lt_add_left hj _
       _=(i+1)*n:=by ring
       _≤m*n:=Nat.mul_le_mul_right n hi

theorem positions (w ell e q k:ℕ) (hq:q<ell) (hk:k<e) (u:Key) (hu:u∈grid e q):
    (addr w ell e q k u).1+w≤bank w ell e ∧ (addr w ell e q k u).2.1+w≤bank w ell e ∧
      (addr w ell e q k u).2.2+w≤bank w ell e:=by
  obtain ⟨hr,hi,hj⟩:=bounds hu
  have x:=address_lt _ _ _ _ (hr.trans_lt hq) hi
  have y:=address_lt (q-u.1) u.2.2 ell e ((Nat.sub_le q u.1).trans_lt hq) hj
  have z:=address_lt _ _ _ _ (address_lt _ _ _ _ hi hj) hk
  have step' (v lim:ℕ) (h:v<lim):w*v+w≤w*lim:=by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left w h
  dsimp only [addr,xAddr,yAddr,tAddr,bank]
  exact ⟨step' _ _ (by omega),step' _ _ (by omega),step' _ _ (by omega)⟩

#print axioms schedule
#print axioms positions
end Paper7.PermissionCoordinateGrid
