import Paper7.AL2IndexedAddresses
import Paper7.MainUniformRasterEmitter

/-! AL2's complete table on the two actual small alphabets. A single
ordinary file transducer takes only the tagged precision specification.
It writes one status bit and the complete routing residue for every pair. -/
noncomputable section
namespace Paper7.EffectivePrecision.Indexed
open NativeDfsControl NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open FinitePrecision (narrow)
open UniformStream Raster

def Spec.table (p:Spec):Files.Word:=tables Spec.width Spec.h Spec.word p

theorem table_length (p:Spec):p.table.length=2^p.width*(p.h+1):=by
  simp only [Spec.table,Raster.tables,UniformStream.file,NormalBarrier.QuotientRecovery.Collection.Stream.bytes_len,Raster.count]

theorem exact_row (p:Spec) (x y:ℕ) (j:Fin (p.h+1)):
    p.table[address p x y*(p.h+1)+j.val]?=(p.word (address p x y))[j.val]?:=by
  let i:Fin (2^p.width):=⟨address p x y,address_lt p x y⟩
  apply (Raster.lookup Spec.width Spec.h Spec.word p i j).mpr
  rw [word_size];exact j.isLt

theorem header_bound (op:Op) (h:ℕ):let p:=spec op h
    p.header.length+1≤10+2*h+(op.inputs h).1:=
  by
    dsimp only
    have lo:∀p:Spec,p.header.length+1=p.k.code.val+1+(2*p.h+p.a+1)+1:=by
      intro p;rw [Spec.header,List.length_append,ResidueSegments.unary_length,params,NativeDfsLeaf.Product.pair_size]
      simp only [tally,List.length_replicate]
    rw [lo]
    have tag:((spec op h).k.code.val)<7:=(spec op h).k.code.isLt
    have aux:(spec op h).a≤(op.inputs h).1:=by
      cases op with
      | ring w o=>cases o <;> exact Nat.zero_le _
      | inverse=>exact Nat.zero_le _
      | extend=>exact le_rfl
      | shift a w | division a w=>exact Nat.le_add_right .. 
    change _+1+(2*h+_+1)+1≤_
    omega

theorem pairs_at_peak (op:Op) (h H:ℕ) (a:(op.inputs h).1≤H) (b:(op.inputs h).2≤H):
    2^(spec op h).width≤(2^H)^2:=by
  let x:=spec op h
  have dims:=spec_widths op h
  have hx:x.xw≤H:=(congrArg Prod.fst dims).le.trans a
  have hy:x.yw≤H:=(congrArg Prod.snd dims).le.trans b
  rw [Spec.width,pow_add,pow_two]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hx) (Nat.pow_le_pow_right (by decide) hy)

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(op:Op) (h:ℕ),let p:=spec op h
    let P:=2^((op.inputs h).1+(op.inputs h).2)*(A*(10+2*h+(op.inputs h).1)^e)
    ∃t≤P,FileCall.Returns D o (Fields.word p.header) (Fields.word p.table) t P ∧
      p.table.length=2^((op.inputs h).1+(op.inputs h).2)*(h+1) ∧
      ∀(hh:h≤op.width) (x y:ℕ),op.legal x y→∀j:Fin (h+1),
        p.table[address p x y*(h+1)+j.val]?=(true::encode h (narrow hh (op.table op.width x y)))[j.val]?:=by
  obtain ⟨D,o,A,e,run_⟩:=Raster.generate Spec.header Spec.width Spec.h Spec.word read_width read_height raster_word
    (fun p i _=>word_size p i)
  refine ⟨D,o,A,e,?_⟩;intro op h
  let p:=spec op h
  have dims:=spec_widths op h
  have width_:p.width=(op.inputs h).1+(op.inputs h).2:=congrArg (fun q:ℕ×ℕ=>q.1+q.2) dims
  obtain ⟨t,ct,ret⟩:=run_ p
  have cost : 2^p.width*(A*(p.header.length+1)^e)≤
      2^((op.inputs h).1+(op.inputs h).2)*(A*(10+2*h+(op.inputs h).1)^e):=by
    rw [width_];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (header_bound ..) _))
  refine ⟨t,ct.trans cost,space_mono ret cost,?_,?_⟩
  · change p.table.length=_;rw [table_length,width_];rfl
  · intro hh x y ok j
    exact (exact_row p x y j).trans (congrArg (fun bits:Files.Word=>bits[j.val]?) (word_legal op hh x y ok))

end Paper7.EffectivePrecision.Indexed
#print axioms Paper7.EffectivePrecision.Indexed.exact_row
#print axioms Paper7.EffectivePrecision.Indexed.pairs_at_peak
#print axioms Paper7.EffectivePrecision.Indexed.original
