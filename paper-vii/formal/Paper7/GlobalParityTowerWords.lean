import Paper7.GlobalParityBinaryTower

/-! The deterministic quadratic tower on binary words. One product doubles
the word length using five smaller products and three full half-word XORs.
The coordinate-one element for the extension step is generated recursively. -/
namespace Paper7.GlobalParityTowerWords
open GlobalParityBinaryTower GlobalParityBinaryQuadratic
abbrev Word (i:ℕ):=Fin (width i)→F
def low (x:Word (i+1)):Word i:=x∘Fin.castAdd (width i)
def high (x:Word (i+1)):Word i:=x∘Fin.natAdd (width i)
def join (x y:Word i):Word (i+1):=Fin.append x y
def add (x y:Word i):Word i:=fun j=>x j+y j
def pivot:(i:ℕ)→Word i
  | 0=>fun _=>1
  | i+1=>join 0 (pivot i)
def product:(i:ℕ)→Word i→Word i→Word i
  | 0,x,y=>fun _=>x ⟨0,by decide⟩*y ⟨0,by decide⟩
  | i+1,x,y=>
    let p:=product i (low x) (low y)
    let q:=product i (high x) (high y)
    let r:=product i (low x) (high y)
    let s:=product i (high x) (low y)
    let t:=product i (pivot i) q
    join (add p t) (add (add r s) q)
theorem halves (x y:Word i):low (join x y)=x ∧ high (join x y)=y:=by
  exact ⟨funext (fun _=>Fin.append_left ..),funext (fun _=>Fin.append_right ..)⟩
theorem coords (z:(tower (i+1)).K):(tower (i+1)).coords z=join ((tower i).coords z.re) ((tower i).coords z.im):=rfl
theorem pivot_correct (i:ℕ):pivot i=(tower i).coords (tower i).pivot:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [coords];change join 0 (pivot i)=join ((tower i).coords 0) ((tower i).coords (tower i).pivot)
    rw [map_zero,ih]
theorem correct (i:ℕ) (x y:(tower i).K):product i ((tower i).coords x) ((tower i).coords y)=(tower i).coords (x*y):=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [product,coords x,coords y,coords (x*y)]
    simp only [(halves ..).1,(halves ..).2,pivot_correct,ih]
    obtain ⟨re_,im_⟩:=GlobalParityQuadraticCoordinates.multiply (tower i).pivot x y
    rw [re_,im_,mul_assoc (tower i).pivot x.im y.im]
    simp only [map_add];rfl
def steps:ℕ→ℕ
  | 0=>1
  | i+1=>5*steps i+3*width i
theorem price (i:ℕ):steps i≤(width i)^3:=by
  induction i with
  | zero=>decide
  | succ i ih=>
    rw [steps,width]
    have positive:0<width i:=by rw [dimension];exact Nat.two_pow_pos _
    have sq:width i≤width i*width i:=Nat.le_mul_of_pos_right _ positive
    have cu:width i*width i≤width i*width i*width i:=Nat.le_mul_of_pos_right _ positive
    nlinarith
#print axioms correct
#print axioms price
end Paper7.GlobalParityTowerWords
