import Paper7.RegionSquareLayout
import Paper7.RegionSquareFoldMachine
/-! Cost composition for the two real folds. The same exponential
factor is used when adding the work of all polynomially many calls. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open NativeDfsControl NativeDfsControl.Files CircuitBlocks.SparseCSP
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def gain (C:ℝ) (s:Instance):ℝ:=(2:ℝ)^(C*exponent (width s.b))
theorem gain_one {C:ℝ} (hc:0≤C) (s:Instance):1≤gain C s:=
  Real.one_le_rpow (by norm_num) (mul_nonneg hc (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

def Paid (D:Decider) (o:Fin D.k) (input result:Word) (P:ℕ) (F:ℝ):Prop:=
  ∃t:ℕ,(t:ℝ)≤(P:ℝ)*F ∧ FileCall.Returns D o (Fields.word input) (Fields.word result) t P

theorem Paid.raise {D:Decider} {o:Fin D.k} {xs ys:Word} {P Q:ℕ} {F:ℝ} (h:Paid D o xs ys P F)
    (growth:P≤Q) (pos:0≤F):Paid D o xs ys Q F:=by
  obtain ⟨t,time_,done_⟩:=h
  exact ⟨t,time_.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr growth) pos),space_mono done_ growth⟩

theorem add_time (u t H Q:ℕ) (F:ℝ) (one:1≤F) (lead:u≤H+t) (rest:(t:ℝ)≤(Q:ℝ)*F):
    (u:ℝ)≤((H+Q:ℕ):ℝ)*F:=by
  have nat_:(u:ℝ)≤(H:ℝ)+(t:ℝ):=by exact_mod_cast lead
  rw [Nat.cast_add,add_mul]
  exact nat_.trans (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) one) rest)

theorem fold_time (t H Q:ℕ) (F:ℝ) (one:1≤F) (clock:(t:ℝ)≤(H:ℝ)*(1+(Q:ℝ)*F)):
    (t:ℝ)≤((H*(1+Q)+16*Q:ℕ):ℝ)*F:=by
  have nonneg:0≤F:=by linarith
  have head:1+(Q:ℝ)*F≤((1+Q:ℕ):ℝ)*F:=by push_cast;rw [add_mul,one_mul];linarith
  apply (clock.trans (mul_le_mul_of_nonneg_left head (Nat.cast_nonneg H))).trans
  rw [←mul_assoc,←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..)) nonneg

theorem cells (d k:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∃C:ℝ,0≤C ∧
    ∀(z:Cell) (U:ℕ),2≤z.s.b→Sparse z.s d k→Fits z.s U→
      Paid Z o z.input ((z.s.inner z.y).reply z.i.val) (A*(U+1)^e) (gain C z.s):=by
  obtain ⟨D,r,H,h,C,C0,solve⟩:=block_machine d k
  obtain ⟨Z,o,B,b,wrap⟩:=callback cell_file cell_answer D r
  have poly:PolyBound (fun n=>B*(n+1)^b+H*(n+1)^h):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,fee⟩:=poly;refine ⟨Z,o,A,e,C,C0,?_⟩
  intro z U large sparse fits
  let P:=H*(z.s.b+1)^h;let R:=B*(z.input.length+z.problem.output.length+1)^b
  obtain ⟨t,ht,body⟩:=solve z.s z.i z.y large sparse
  obtain ⟨u,hu,ret⟩:=wrap z t P body
  have rr:R≤B*(U+1)^b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (fits.cell z.y z.i) 1) _)
  have pp:P≤H*(U+1)^h:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right fits.blocks 1) _)
  have actual:Paid Z o z.input ((z.s.inner z.y).reply z.i.val) (R+P) (gain C z.s):=
    ⟨u,add_time u t R P _ (gain_one C0 _) hu ht,ret⟩
  exact actual.raise ((Nat.add_le_add rr pp).trans (fee U)) ((zero_le_one' ℝ).trans (gain_one C0 _))

theorem rows (d k:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∃C:ℝ,0≤C ∧
    ∀(z:Public) (U:ℕ),2≤z.s.b→Sparse z.s d k→Fits z.s U→
       Paid Z o z.input (z.s.outer.reply z.j.val) (A*(U+1)^e) (gain C z.s):=by
  obtain ⟨D,r,H,h,C,C0,visit⟩:=cells d k
  obtain ⟨K,j,B,b,product⟩:=Fold.machine true D r
  obtain ⟨Z,o,G,g,prepare⟩:=forward public_file K j
  let q:=fun n:ℕ=>H*(n+1)^h
  let l:=fun n:ℕ=>B*(n+1)^b
  let head:=fun n:ℕ=>G*(n+1)^g
  have poly:PolyBound (fun n=>head n+1+(l n*(1+q n)+16*q n)):=by
    dsimp only [head,l,q]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,fee⟩:=poly;refine ⟨Z,o,A,e,C,C0,?_⟩
  intro z U large sparse fits
  let x:=z.s.inner z.y;let Q:=q U;let F:=gain C z.s;let R:=B*(x.file.length+1)^b;let V:=G*(z.input.length+1)^g
  have f1:1≤F:=gain_one C0 _;have f0:0≤F:=by linarith
  have sub (i:ℕ) (live:i<x.n):Paid D r (x.request i) (x.reply i) Q F:=visit ⟨z.s,z.y,⟨i,live⟩⟩ U large sparse fits
  obtain ⟨t,ht,run⟩:=product x ((Q:ℝ)*F) Q (by change 0<z.s.b;omega) (Nat.zero_lt_succ _)
    (mul_nonneg (Nat.cast_nonneg _) f0) sub
  have word:x.acc true x.n=z.s.outer.value z.j.val:=inner_value z.s z.y
  rw [word] at run
  obtain ⟨u,hu,ret⟩:=prepare z _ t (R+16*Q) run
  have rr:R≤l U:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (fits.inner z.y) 1) _)
  have vv:V≤head U:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (fits.public_ z.j) 1) _)
  let bill:=R*(1+Q)+16*Q
  have clock:(t:ℝ)≤(bill:ℝ)*F:=fold_time t R Q F f1 ht
  have cost:(u:ℝ)≤((V+1+bill:ℕ):ℝ)*F:=add_time u t (V+1) bill F f1 hu clock
  have room:R≤R*(1+Q):=Nat.le_mul_of_pos_right _ (by omega)
  have ready:Paid Z o z.input (z.s.outer.reply z.j.val) (V+1+bill) F:=⟨u,cost,space_mono ret (by
    change max V (R+16*Q)≤V+1+(R*(1+Q)+16*Q);omega)⟩
  have cap:V+1+bill≤head U+1+(l U*(1+Q)+16*Q):=Nat.add_le_add (Nat.add_le_add_right vv 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ rr) _)
  exact ready.raise (cap.trans (fee U)) f0

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.cells
#print axioms Paper7.RegionHierarchy.Square.rows
