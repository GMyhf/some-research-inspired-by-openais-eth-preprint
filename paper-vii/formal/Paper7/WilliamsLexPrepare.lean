import Paper7.WilliamsLexInput
import Paper7.WilliamsLexRun
import Paper7.MainUniformWorkTape
import Paper7.WilliamsHierarchyClock

noncomputable section
namespace Paper7.WilliamsLex.InputFile
open WilliamsHierarchy WilliamsTableau WilliamsCertificate NativeDfsControl NativeDfsControl.Files
open MainUniform MainUniform.Numbers ReductionLanguages
variable (p:WilliamsHierarchy.Program) (A:ℕ)
def sheet (w:Files.Word):Files.Word:=header (2^width p A w) (A*((original p A w).length+1)) (original p A w)
def index (w:Files.Word):ℕ:=FiniteThreshold.number (address p A w)
def source (w:Files.Word):Files.Word:=prepared (sheet p A w) (index p A w)
def charge (w:Files.Word):ℕ:=w.length+2^width p A w
theorem generate:WorkTape.Priced (charge p A) (id:Files.Word→Files.Word) (source p A):=by
  let page:=fun w:Files.Word=>Files.pair (tally (2^width p A w)) w
  have base (w:Files.Word):w.length≤charge p A w:=Nat.le_add_right ..
  have orig:Computes page (id:Files.Word→Files.Word):=(copy page).computes.second
  have cap:N page (fun w=>2^width p A w):=(copy page).computes.first
  have hdr:Computes page (sheet p A):=cap.both ((orig.then_ (exponent_ p A)).both
    ((orig.then_ (split_ p A).first).both (constant page []).computes))
  have numbers:=numeric (width p A) (address p A) (orig.then_ (width_ p A)) cap (orig.then_ (addr_file p A))
  have coded:Computes page (fun w=>encode (sheet p A w)):=hdr.then_ (substitute (sheet p A) (fun b=>[true,b])).computes
  exact WorkTape.read_after (WorkTape.preserve (WorkTape.exponential (id:Files.Word→Files.Word) (width p A) (width_ p A)) base) base
    (coded.append ((constant page [false]).computes.append numbers))
theorem in_range (w:Files.Word):width p A w≤bias p A*(w.length+1):=by
  have small:(original p A w).length≤w.length:=(List.length_take_le ..).trans (recover_le p A w.length)
  change  A*((original p A w).length+1)+1+(A*((original p A w).length+1)+2+lanes p)≤(2*A+3+lanes p)*(w.length+1)
  have d:=Nat.mul_le_mul_left A (Nat.add_le_add_right small 1)
  have f:=Nat.zero_le ((lanes p)*w.length);nlinarith
theorem fee (K e:ℕ):∃H:ℕ,∀w:Files.Word,
    3*K*(charge p A w+1)^e+2*w.length+3≤2^(H*(w.length+1)):=by
  have P:PolyBound (fun b:ℕ=>3*K*(b+1)^e+2*b+3):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,d,pay⟩:=P
  obtain ⟨L,l⟩:=WilliamsHierarchy.exponentialCap B d 0 0
  refine ⟨L*(bias p A+2),?_⟩;intro w
  let n:=w.length;let c:=bias p A;let m:=(c+1)*(n+1)
  have nc:n≤m:= (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))
  have wc:width p A w≤m+1:=(in_range p A w).trans (by dsimp only [m,c,n];rw [Nat.add_mul,one_mul];omega)
  have cap:charge p A w≤m+2^(m+1):=Nat.add_le_add nc (Nat.pow_le_pow_right Nat.zero_lt_two wc)
  have raw:w.length≤charge p A w:=Nat.le_add_right ..
  have b:=pay (charge p A w)
  change 3*K*(charge p A w+1)^e+2*charge p A w+3≤B*(charge p A w+1)^d at b
  have schedule:=l m
  have le:B*(m+2^(m+1)+1)^d≤2^(L*(m+1)):=by omega
  have exponent:m+1≤(c+2)*(n+1):=by dsimp only [m];nlinarith
  calc  3*K*(charge p A w+1)^e+2*w.length+3≤B*(charge p A w+1)^d:=by omega
        _≤B*(m+2^(m+1)+1)^d:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right cap 1) _)
        _≤2^(L*(m+1)):=le
        _≤_:=Nat.pow_le_pow_right Nat.zero_lt_two ((Nat.mul_le_mul_left L exponent).trans_eq (Nat.mul_assoc ..).symm)
end Paper7.WilliamsLex.InputFile
#print axioms Paper7.WilliamsLex.InputFile.generate
#print axioms Paper7.WilliamsLex.InputFile.fee
