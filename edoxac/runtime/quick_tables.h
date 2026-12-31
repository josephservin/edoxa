#pragma once
// The numbers of quick.h, cut off after the last digit. proofs/EdoxaProofs/Quick.lean has the same and proves that they are right; proofs/check.sh
// compares the two texts.
#include "ball64.h"

namespace quick {

using ball64::Wide;
constexpr Wide W(uint64_t hi, uint64_t lo) { return (Wide)hi << 64 | lo; }

// e^(i/32) * 2^127
inline constexpr Wide Exp32[23] = {
    W(0x8000000000000000, 0x0000000000000000), W(0x84102b00893f64c7, 0x05e841d5d4064bd3), W(0x88415abbe9a76bea, 0xd8d00cf112e4d4a8),
    W(0x8c949b83a7066b44, 0x9e8c66dd40755e14), W(0x910b022db7ae67ce, 0x76b441c27035c6a1), W(0x95a5ac59b963ca80, 0x9bb3e062cebec9a5),
    W(0x9a65c0b85ac1a96a, 0x7062465be33249a2), W(0x9f4c6f5508ee5d51, 0xbbdee0206028ab6b), W(0xa45af1e1f40c333b, 0x3de1db4dd55f29a7),
    W(0xa9928c067d67bb65, 0x16cc14c91b4fdb27), W(0xaef48bb022ffa9da, 0x89923298baa201e1), W(0xb4824965fca1967e, 0xd7cc08291bd3a598),
    W(0xba3d289edf7b5311, 0xa3c5b2cd849202e2), W(0xc026981a3daa2e5d, 0x65cddb8c44a5ecea), W(0xc640123bd8007ee1, 0x26da076c298885f7),
    W(0xcc8b1d6a58ee609b, 0x8c7b829a74501497), W(0xd3094c70f034de4b, 0x96ff7d5b6f99fcd8), W(0xd9bc3ee407caf517, 0x6670eb831541ab5f),
    W(0xe0a5a1892b223221, 0x955289dd211002f5), W(0xe7c72ec23ac545bf, 0x66c74a26eccc4bb2), W(0xef22aefc071e02e5, 0x44bd8397b6d52de2),
    W(0xf6b9f9206e0a0fc3, 0xabd8e26ffed26645), W(0xfe8ef30c17c644e9, 0x61db684632cb9121),
};
// e^(j/1024) * 2^127
inline constexpr Wide Exp1024[32] = {
    W(0x8000000000000000, 0x0000000000000000), W(0x80200400555aaaee, 0xf1c7367437493bd5), W(0x80401002ab000889, 0x3ea0eadeb97a6479),
    W(0x8060240901b040d4, 0xe744a71efe4d3866), W(0x808040155aabbbe9, 0x451521693554f733), W(0x80a06429b7b34203, 0x10cc773a8a236bc9),
    W(0x80c090481b081ba0, 0x6f2ac8f58cb02cd4), W(0x80e0c472876c31a5, 0x05a8f6f454bcea20), W(0x810100ab00222d86, 0x1931c15e39b44e99),
    W(0x812144f388ed997e, 0xb8e40caf5f58b8b4), W(0x8141914e261300cb, 0xf6e18da0ea8ed3a5), W(0x8161e5bcdc580ff1, 0x312da00178b1fca3),
    W(0x81824241b103b504, 0x6ca08d0e773b6516), W(0x81a2a6dea9de4002, 0xc3f4070041291ccf), W(0x81c31395cd31832c, 0xecee20bc7b91b34f),
    W(0x81e3886921c8f36b, 0xd5b08a0413400594), W(0x8204055aaef1c8bd, 0x5c3259f4822735a2), W(0x82248a6c7c7b1ea9, 0x21eb3356ad10d664),
    W(0x824517a092b614bd, 0x7db70ff8c0313422), W(0x8265acf8fa75ef14, 0x8dfa8233fc6b810d), W(0x82864a77bd1036e1, 0x6d0fbdc36f1fc743),
    W(0x82a6f01ee45cdb05, 0x8a053b351b7f162b), W(0x82c79df07ab650ae, 0x27b74b8436b9b9ef), W(0x82e853ee8af9b3fa, 0x044e73d0c80bb990),
    W(0x8309121b2086e8a7, 0x2b2cebaf4adbb70d), W(0x8329d8784740bac8, 0xf3561b31e3f800e1), W(0x834aa7080b8cff86, 0x2c5b78945ba79cff),
    W(0x836b7dcc7a54b5df, 0x7bdaa85c64edccbd), W(0x838c5cc7a104277d, 0xed9945c8cf3484c2), W(0x83ad43fb8d8b0989, 0xb84b3c941ac6253f),
    W(0x83ce336a4e5c9d89, 0x39112059924302f7), W(0x83ef2b15f26fd248, 0x27bc71578bc8b40e),
};
// 2^128 / q!, from q = 2 on
inline constexpr Wide Inverses[10] = {
    W(0x8000000000000000, 0x0000000000000000), W(0x2aaaaaaaaaaaaaaa, 0xaaaaaaaaaaaaaaaa), W(0x0aaaaaaaaaaaaaaa, 0xaaaaaaaaaaaaaaaa),
    W(0x0222222222222222, 0x2222222222222222), W(0x005b05b05b05b05b, 0x05b05b05b05b05b0), W(0x000d00d00d00d00d, 0x00d00d00d00d00d0),
    W(0x0001a01a01a01a01, 0xa01a01a01a01a01a), W(0x00002e3bc74aad8e, 0x671f5583911ca002), W(0x0000049f93edde27, 0xd71cbbc05b4fa999),
    W(0x0000006b99159fd5, 0x138e3f9d1f92e0df),
};
// log 2 * 2^192, the lowest limb first
inline constexpr uint64_t Log2[3] = {0x40f343267298b62d, 0xc9e3b39803f2f6af, 0xb17217f7d1cf79ab};

} // namespace quick
