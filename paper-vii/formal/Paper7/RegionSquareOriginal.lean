import Paper7.RegionSquareClocks
import Paper7.RegionSquareOutput
import Paper7.RegionSquareLiterals
/-! The actual public/private square-root family of D4. A fixed ordinary
machine reads the original signed block clauses, enumerates every complete
public assignment, computes every private count, multiplies and adds, and
prints the exact unsigned answer on a standard binary track. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open NativeDfsControl NativeDfsControl.Files CircuitBlocks.SparseCSP
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem original (d k:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∃C:ℝ,0≤C ∧
    ∀s:Instance,2≤s.b→Sparse s d k→let w:=width s.b;let P:=A*(w+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(2:ℝ)^(C*(Real.sqrt w/Real.sqrt (Real.logb 2 w))) ∧
        FileCall.Returns Z o (Fields.word s.source) (Fields.word s.output) t P:=by
  obtain ⟨D,r,H,h,C,C0,row_⟩:=rows d k
  obtain ⟨M,j,B,b,sum⟩:=Fold.machine false D r
  obtain ⟨Z,o,G,g,issue⟩:=callback outer_file original_output M j
  obtain ⟨K,k0,house⟩:=measured d k
  let cap:=fun n:ℕ=>K*(n+1)^k0
  let q:=fun n:ℕ=>H*(cap n+1)^h
  let agg:=fun n:ℕ=>B*(cap n+1)^b
  let post:=fun n:ℕ=>G*(2*cap n+1)^g
  have poly:PolyBound (fun n=>post n+(agg n*(1+q n)+16*q n)):=by
    dsimp only [cap,q,agg,post]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,fee⟩:=poly;refine ⟨Z,o,A,e,C,C0,?_⟩
  intro s large sparse
  let U:=cap s.b;let x:=s.outer;let F:=gain C s;let Q:=q s.b;let R:=B*(x.file.length+1)^b;let J:=G*(s.source.length+s.returned.length+1)^g
  have fits:Fits s U:=house s sparse
  have nonneg:0≤F:= (zero_le_one' ℝ).trans (gain_one C0 s)
  have values (i:ℕ) (live:i<x.n):Paid D r (x.request i) (x.reply i) Q F:=
    row_ ⟨s,⟨i,live⟩⟩ U large sparse fits
  obtain ⟨t,ht,run⟩:=sum x ((Q:ℝ)*F) Q (Nat.two_pow_pos _) (Nat.zero_lt_succ _) (mul_nonneg (Nat.cast_nonneg _) nonneg) values
  change FileCall.Returns M j (Fields.word s.outer.file) (Fields.word (Arithmetic.bits (wordWidth s.b) (s.outer.acc false s.outer.n))) t (R+16*Q) at run
  rw [outer_value] at run
  obtain ⟨u,hu,ret⟩:=issue s t (R+16*Q) run
  have len:s.returned.length=wordWidth s.b:=Arithmetic.length_bits ..
  have jj:J≤post s.b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have:=fits.raw;have:=fits.width_;rw [len];dsimp only [U] at *;omega) _)
  have rr:R≤agg s.b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right fits.outer 1) _)
  let bill:=R*(1+Q)+16*Q
  have clock:(t:ℝ)≤(bill:ℝ)*F:=fold_time t R Q F (gain_one C0 s) ht
  have total:(u:ℝ)≤((J+bill:ℕ):ℝ)*F:=add_time u t J bill F (gain_one C0 s) hu clock
  have p0:J+bill≤A*(s.b+1)^e:=(Nat.add_le_add jj (Nat.add_le_add_right (Nat.mul_le_mul_right _ rr) _)).trans (fee s.b)
  have bb:s.b≤width s.b:=(Nat.le_mul_of_pos_right _ (show 0<s.b by omega)).trans (Nat.le_add_right ..)
  have pay:J+bill≤A*(width s.b+1)^e:=p0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right bb 1) _))
  have grow:R≤R*(1+Q):=Nat.le_mul_of_pos_right _ (by omega)
  have workspace:J+(R+16*Q)≤J+bill:=by dsimp only [bill];omega
  exact ⟨u,total.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr pay) nonneg),space_mono ret (workspace.trans pay)⟩

theorem signed_clauses (d k:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∃C:ℝ,0≤C ∧
    ∀s:Instance,2≤s.b→Sparse s d k→let w:=width s.b;let P:=A*(w+1)^e
      let count:=Nat.card {a:s.Assignment//s.satisfies a}
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(2:ℝ)^(C*(Real.sqrt w/Real.sqrt (Real.logb 2 w))) ∧
        FileCall.Returns Z o (Fields.word s.source) (Fields.word ((Arithmetic.bits (w+1) count).reverse)) t P:=by
  obtain ⟨Z,o,A,e,C,C0,run⟩:=original d k
  refine ⟨Z,o,A,e,C,C0,?_⟩;intro s large sparse
  obtain ⟨t,price,actual⟩:=run s large sparse
  refine ⟨t,price,?_⟩
  rw [←original_count];exact actual

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.original
#print axioms Paper7.RegionHierarchy.Square.signed_clauses
