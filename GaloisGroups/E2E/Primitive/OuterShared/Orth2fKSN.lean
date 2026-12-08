import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Defs
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.FieldGauss
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.RREF
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.BoseMesner
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Construct
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.EntryBounds
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Induction
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomThm32
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.EquivBridge
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Bridge
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomAPI

/-!
# Shared even-characteristic orthogonal `K_{SN}` bridge

Thin barrel re-exporting all modules of the shared orthogonal `K_{SN}` development:
* `Defs`: geometric inputs, `𝔽_q`/`𝔽_{q²}` operations, `enumN1Vecs` (`Q(v)=1`), `buildAdjS`,
  `buildTransvAct`, `orth2fKSNBuildP`, `orth2fKSNDicksonSLPP`;
* `FieldGauss`: general `q = 2^f` Artin–Schreier field extension and Gauss sum `C_θ`;
* `RREF`: computable `ℚ` and `ℚ[T]/(Φ_{p₀})` row selection (`selectIndepRowDataInt`, `selectIndepRowDataCyc`, `matRankCyc`);
* `BoseMesner`: Bose–Mesner eigenspace, idempotent, Gauss-sum, and precision bounds;
* `Construct`: computable poly-time geometric constructors `(buildPsi, buildB1Block, buildVSBlock,
  buildEThetaInt, buildWThetaBlock, buildZ0Witness, orth2fKSNGeomBuildP)` with soundness & cost;
* `EntryBounds`: polynomial bit-length and dimension bounds for `orth2fKSNGeomBuildP` outputs;
* `Induction`: Theorem 3.2 geometric split, Walsh/Fourier Schur reduction, transvection Dickson sign,
  and `O^+` / inductive `O^-` non-vanishing;
* `GeomThm32`: completeness of `orth2fKSNGeomBuildP` via `O^+_4` (`GeomO4PlusInst`), `O^-_6` (`GeomO6MinusInst`),
  and the general Theorem 3.2 inductive step (`GeomThm32Step`);
* `EquivBridge`: automatic `(ksnL, ksnQ, ksnR)` equivariance & determinant identities on `ksnGOV` / `ksnOmega`
  and `mProjKSNMatrix_nonvanishing`;
* `Bridge`: genuine `O^-_6(2^f)` base instantiation (`O6mKSNBundle.toO6mBaseData`,
  `o6m_bundle_concrete_nonvanishing`), unified geometric Dickson-SLP pipeline
  (`orth2fKSNDicksonFromGeomP`, `orth2fKSNGeomCosetSepP`), and coset separation;
* `GeomAPI`: caller-friendly `(L, Q, R)`-free completeness, `Ω`-invariance, coset anti-invariance,
  and dyadic complex coset-separation wrappers for `orth2fKSNGeomCosetSepP`.
-/
